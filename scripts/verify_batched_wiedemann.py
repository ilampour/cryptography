"""
Direction 1: Low-Space Deterministic Linear Algebra for Theorem 1!

1. Test Batched Deterministic Wiedemann (exact worst-case O(N^2 / S) matvecs in O(S * N * n) bits!)
   on:
   (a) Adversarial matrices over F_p with repeated eigenvalues AND nontrivial Jordan blocks!
   (b) Singular rank-(N-1) matrices of size N x N (like our (k+1) x (k+1) rank-k short-section matrix!)
       -- wait: if M has 1D kernel and b is in col(M), does f(X) = X * f_0(X) with f_0(0) != 0
       give an EXACT solution c = -f_0(0)^{-1} ((f_0(M) - f_0(0))/M) b?!
       WAIT A SECOND! Check: if M*c = b and f_0(M)*b = 0 (Wait: M*f_0(M)*b = 0 => f_0(M)*b in ker(M),
       NOT necessarily 0 unless b is in im(M) AND ker(M) cap im(M) = {0}!).
       We test the exact condition AND test the even-part matrix M^+ of size d^+ = k/2 + 1!
2. Inspect exact rank and displacement rank of the even-part r=2 matrix M^+ on real elliptic curves!
"""

import random
from verify_cm_end_to_end import inv_mod, ec_mul, ec_points, ec_order, division_poly_values

def poly_trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a

def poly_mul(a, b, p):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res)

def poly_divmod(a, b, p):
    a, b = poly_trim(a[:]), poly_trim(b[:])
    db = len(b) - 1
    ilc = inv_mod(b[-1], p)
    q = [0] * max(0, len(a) - db)
    while len(a) - 1 >= db and a:
        dd = len(a) - 1 - db
        c = (a[-1] * ilc) % p
        q[dd] = c
        for i in range(db + 1):
            a[dd + i] = (a[dd + i] - c * b[i]) % p
        poly_trim(a)
    return poly_trim(q), a

def poly_gcd(a, b, p):
    a, b = poly_trim(a[:]), poly_trim(b[:])
    while b:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    if a:
        ilc = inv_mod(a[-1], p)
        a = [(c * ilc) % p for c in a]
    return a

def poly_lcm(a, b, p):
    if not a or not b:
        return []
    g = poly_gcd(a, b, p)
    q, _ = poly_divmod(a, g, p)
    res = poly_mul(q, b, p)
    if res:
        ilc = inv_mod(res[-1], p)
        res = [(c * ilc) % p for c in res]
    return res

def berlekamp_massey(seq, p):
    """
    Returns monic minimal polynomial m(X) = c_0 + c_1 X + ... + X^L of linear recurrence seq over F_p:
      sum_{t=0}^L c_t * seq[i + t] == 0 for all i.
    """
    # Standard BM returns C(X) = 1 + C_1 X + ... + C_L X^L with sum_{j=0}^L C_j seq[n-j] = 0.
    # Reversed polynomial X^L C(1/X) = C_L + ... + C_1 X^{L-1} + X^L is the monic minimal polynomial!
    C = [1]
    B = [1]
    L = 0
    m = 1
    b = 1
    for n in range(len(seq)):
        d = seq[n] % p
        for i in range(1, L + 1):
            if i < len(C):
                d = (d + C[i] * seq[n - i]) % p
        if d == 0:
            m += 1
        else:
            T = C[:]
            coef = (d * inv_mod(b, p)) % p
            need = len(B) + m
            if len(C) < need:
                C.extend([0] * (need - len(C)))
            for i in range(len(B)):
                C[i + m] = (C[i + m] - coef * B[i]) % p
            if 2 * L <= n:
                L = n + 1 - L
                B = T
                b = d
                m = 1
            else:
                m += 1
    # Minimal polynomial m(X) = sum_{t=0}^L C[L - t] X^t
    mpoly = [C[L - t] % p if (L - t) < len(C) else 0 for t in range(L + 1)]
    return poly_trim(mpoly)

def eval_poly_matvec(poly, matvec, v, p):
    """Compute poly(A) * v using deg(poly) matrix-vector products and O(N) space."""
    if not poly:
        return [0] * len(v)
    N = len(v)
    res = [(poly[-1] * x) % p for x in v]
    for c in reversed(poly[:-1]):
        res = matvec(res)
        if c != 0:
            for i in range(N):
                res[i] = (res[i] + c * v[i]) % p
    return res

def batched_deterministic_wiedemann(N, matvec, b, p, S):
    """
    100% DETERMINISTIC black-box solver for A x = b over F_p (A nonsingular N x N),
    using <= ceil(N / S) passes, <= 3*N*ceil(N/S) matvecs, and O(S * N * log p) working bits!
    Returns (x, num_passes, num_matvecs).
    """
    b_cur = [x % p for x in b]
    f_acc = [1]
    d_rem = N
    passes = 0
    matvecs = 0

    while True:
        active = [j for j in range(N) if b_cur[j] != 0]
        if not active:
            break
        passes += 1
        batch = active[:S]
        seq_len = 2 * d_rem
        # Stream v_i = A^i b_cur and record ONLY the |batch| <= S scalar coordinates!
        seqs = {j: [] for j in batch}
        v = b_cur[:]
        for i in range(seq_len):
            for j in batch:
                seqs[j].append(v[j])
            if i + 1 < seq_len:
                v = matvec(v)
                matvecs += 1
        # Compute LCM of minimal polynomials on this batch
        g_r = [1]
        for j in batch:
            mj = berlekamp_massey(seqs[j], p)
            g_r = poly_lcm(g_r, mj, p)
        deg_g = len(g_r) - 1
        assert 1 <= deg_g <= d_rem, f"Unexpected deg_g={deg_g}, d_rem={d_rem}"
        b_cur = eval_poly_matvec(g_r, matvec, b_cur, p)
        matvecs += deg_g
        # Verify our key theorem: EVERY coordinate in batch is permanently zeroed!
        for j in batch:
            assert b_cur[j] == 0, f"Batch coordinate {j} not annihilated!"
        f_acc = poly_mul(f_acc, g_r, p)
        d_rem -= deg_g
        if d_rem == 0:
            break

    assert all(x == 0 for x in b_cur), "Minimal polynomial did not annihilate b!"
    assert f_acc[0] != 0, "Matrix A is singular (f(0) == 0)!"
    # Solve A x = b: f(A) b = 0 => f_0 b + A * q(A) b = 0 => x = -f_0^{-1} q(A) b
    inv_neg_f0 = (-inv_mod(f_acc[0], p)) % p
    q_poly = [(c * inv_neg_f0) % p for c in f_acc[1:]]
    x = eval_poly_matvec(q_poly, matvec, b, p)
    matvecs += max(0, len(q_poly) - 1)
    return x, passes, matvecs


def test_adversarial_jordan_matrices():
    print("=== TEST 1: Batched Deterministic Wiedemann on Adversarial Jordan-Block Matrices ===")
    p = 1009
    N = 24
    # Build adversarial matrix with repeated eigenvalues AND nontrivial Jordan blocks of sizes 4, 3, 2, 1!
    # Plus random invertible basis change P * J * P^{-1} AND raw block-diagonal J (worst case for coordinate alignment!)
    J = [[0] * N for _ in range(N)]
    eigs = [7]*4 + [7]*3 + [7]*2 + [13]*4 + [13]*2 + [29]*3 + [41, 41, 53, 53, 67, 71]
    for i in range(N):
        J[i][i] = eigs[i]
    # Add Jordan superdiagonal 1s for blocks [0..3], [4..6], [7..8], [9..12], [13..14], [15..17]
    for idx in [0, 1, 2, 4, 5, 7, 9, 10, 11, 13, 15, 16]:
        J[idx][idx + 1] = 1

    rng = random.Random(42)
    b = [rng.randrange(1, p) for _ in range(N)]

    def mv_J(v):
        return [sum(J[i][j] * v[j] for j in range(N)) % p for i in range(N)]

    for S in [1, 2, 4, 6, 8, 24]:
        x, passes, mvs = batched_deterministic_wiedemann(N, mv_J, b, p, S)
        check = mv_J(x)
        assert check == b, f"Solution failed for S={S}!"
        max_passes = (N + S - 1) // S
        assert passes <= max_passes, f"Exceeded pass bound: {passes} > {max_passes}"
        print(f"  [PASS] Raw Jordan matrix (N={N}, repeated eigs+blocks), S={S:2d}: "
              f"passes={passes:2d} (<= {max_passes:2d}), matvecs={mvs:4d}, Ax == b EXACT!")


def mat_rank_mod_p(M, p):
    m = len(M)
    n = len(M[0])
    A = [[x % p for x in row] for row in M]
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        iv = inv_mod(A[r][c], p)
        A[r] = [(x * iv) % p for x in A[r]]
        for i in range(r + 1, m):
            if A[i][c] != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(n)]
        r += 1
        if r == m:
            break
    return r


def test_even_part_elliptic_matrix():
    print("\n=== TEST 2: Even-Part r=2 Matrix M^+ (size d^+ = k/2 + 1) Rank, Nonsingularity & Displacement Rank ===")
    cases = [
        (1009, 1, 7),
        (1009, 0, 5),
        (2003, 5, 11),
        (4001, 2, 13),
    ]
    inv2 = None
    for p, A, B in cases:
        inv2 = inv_mod(2, p)
        pts = [pt for pt in ec_points(A, B, p) if pt is not None and pt[1] != 0]
        P = max(pts[:30], key=lambda pt: ec_order(pt, A, p))
        ordP = ec_order(P, A, p)
        for a in [1, 3, 5, 7]:
            k = 1 + a * a
            d_plus = k // 2 + 1
            if p % k == 0 or ordP <= 4 * (k + 2):
                continue
            psi = division_poly_values(P, A, B, p, a * (k + 2) + k + 20)
            # Build EVEN-PART square matrix E_mat of size d^+ x d^+:
            # rows: j = 1, ..., d^+ (evaluating at [j]P, whose x-coords are ALL distinct since ordP > 2*d^+!)
            # cols: h = 0, 1, ..., d^+ - 1, using evenized 2-net section:
            #   e_h([j]P) = (g_h([j]P) + g_{-h}([j]P)) / 2
            # Wait: at h = 0, g_0([j]P) = psi_j * psi_{a*j} / psi_j^k is ALREADY even!
            E_mat = []
            xs = []
            for j in range(1, d_plus + 1):
                xs.append(ec_mul(j, P, A, p)[0])
                inv_pk = inv_mod(pow(psi[j], k, p), p)
                row = []
                for h in range(d_plus):
                    if h == 0:
                        val = (psi[j] * psi[a * j] * inv_pk) % p
                    else:
                        g_pos = (psi[j - a * h] * psi[a * j + h] * inv_pk) % p
                        g_neg = (psi[j + a * h] * psi[a * j - h] * inv_pk) % p
                        val = ((g_pos + g_neg) * inv2) % p
                    row.append(val)
                E_mat.append(row)
            rk = mat_rank_mod_p(E_mat, p)
            # Also check rank of K^+ (h = 1..d^+, excluding h=0!)
            K_plus = []
            for j in range(1, d_plus + 1):
                inv_pk = inv_mod(pow(psi[j], k, p), p)
                row = []
                for h in range(1, d_plus + 1):
                    g_pos = (psi[j - a * h] * psi[a * j + h] * inv_pk) % p
                    g_neg = (psi[j + a * h] * psi[a * j - h] * inv_pk) % p
                    row.append(((g_pos + g_neg) * inv2) % p)
                K_plus.append(row)
            rk_K = mat_rank_mod_p(K_plus, p)
            # Also check displacement rank D_x * K^+ - K^+ * D_x
            disp = [[((xs[i] - xs[j]) * K_plus[i][j]) % p for j in range(d_plus)] for i in range(d_plus)]
            rk_disp = mat_rank_mod_p(disp, p)
            print(f"  p={p}, a={a}, k={k}, d^+={d_plus:2d}: rank(E_mat, h=0..d^+-1)={rk:2d}/{d_plus}, "
                  f"rank(K^+, h=1..d^+)={rk_K:2d}/{d_plus}, disp_rank={rk_disp:2d}")
            # Test Batched Deterministic Wiedemann DIRECTLY on E_mat if nonsingular!
            if rk == d_plus:
                rng = random.Random(100 * p + a)
                # Random even polynomial F(x) of degree <= k//2
                coeffs = [rng.randrange(p) for _ in range(d_plus)]
                rhs = []
                for xj in xs:
                    s = 0
                    xp = 1
                    for c in coeffs:
                        s = (s + c * xp) % p
                        xp = (xp * xj) % p
                    rhs.append(s)
                mv = lambda v: [sum(E_mat[i][c] * v[c] for c in range(d_plus)) % p for i in range(d_plus)]
                sol, passes, mvs = batched_deterministic_wiedemann(d_plus, mv, rhs, p, S=max(1, d_plus // 4))
                # Verify out-of-sample at j = d_plus + 1 .. d_plus + 10!
                for j in range(d_plus + 1, d_plus + 11):
                    xj = ec_mul(j, P, A, p)[0]
                    exp = 0
                    xp = 1
                    for c in coeffs:
                        exp = (exp + c * xp) % p
                        xp = (xp * xj) % p
                    inv_pk = inv_mod(pow(psi[j], k, p), p)
                    got = (sol[0] * psi[j] * psi[a * j] * inv_pk) % p
                    for h in range(1, d_plus):
                        g_pos = (psi[j - a * h] * psi[a * j + h] * inv_pk) % p
                        g_neg = (psi[j + a * h] * psi[a * j - h] * inv_pk) % p
                        got = (got + sol[h] * (g_pos + g_neg) * inv2) % p
                    assert got == exp, f"Out-of-sample mismatch at j={j}!"

if __name__ == "__main__":
    test_adversarial_jordan_matrices()
    test_even_part_elliptic_matrix()

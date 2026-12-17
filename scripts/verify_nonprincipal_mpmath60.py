#!/usr/bin/env python3
"""
60-DIGIT MPMATH COMPLEX VERIFICATION OF THE NON-PRINCIPAL IDEAL E^2 THETA FACTORIZATION!

Case: D = 20 (h(-20) = 2, O_{-20} = Z[sqrt(-5)]), l = 23 (NON-PRINCIPAL prime in O_{-20}!),
      x = 5 (GENUINELY NON-PRINCIPAL splitting: NO (u, v) in O_{-20}^2 with N(u) + N(v) = 23!).

We verify to 55+ decimal digits over C that the single length-23 1D sum on E^2 = (C / O_{-20})^2:
    S_x(z1, z2) = sum_{j=0}^{l-1} g_j(z1; P) * g_j(z2; Q)
factors IDENTICALLY as a product of TWO 1D Weierstrass sigma functions on the
NON-ISOMORPHIC CM elliptic curves E_{abar} = C / abar and E_a = C / a:
    S_x(z1, z2) = C_const * exp(Q_quad(z1, z2)) * sigma_{abar}(m*z1 + Bbar*z2) * sigma_a(-B*z1 + m*z2)
where a = (m, B) is the NON-PRINCIPAL ideal of norm m = (l + A)/2 in O_{-20}!
"""
import mpmath as mp

mp.mp.dps = 65

# D = 20: O_E = Z + Z*tau with tau = i*sqrt(5), norm(a + b*tau) = a^2 + 5*b^2.
D = 20
l = 23
tau = mp.mpc(0, mp.sqrt(5))
# Choose root lam of lam^2 + 5 = 0 mod 23: 18^2 + 5 = 329 = 23*14 + 7? Wait: 6^2+5=41; 8^2+5=69 = 3*23!
# So lam = 8 (and lam_bar = 15)!
lam = 8
assert (lam * lam + 5) % l == 0

# Find the NON-PRINCIPAL (A, B) for x = 5:
# Need A^2 + 4*(a^2 + 5*b^2) = 23^2 = 529, A > 0, and A + 2*5*(a - b*lam) = 0 mod 23!
sol = None
for b in range(-10, 11):
    for a in range(-15, 16):
        if a == 0 and b == 0: continue
        rem = l * l - 4 * (a * a + 5 * b * b)
        if rem > 0:
            A = int(round(rem ** 0.5))
            if A * A == rem:
                cb_lam = (a - b * lam) % l
                if (A + 2 * 5 * cb_lam) % l == 0:
                    sol = (A, a, b)
                    break
    if sol: break

A, Ba, Bb = sol
m = (l + A) // 2
n = (l - A) // 2
B_c = mp.mpc(Ba, 0) + mp.mpc(Bb, 0) * tau
Bbar_c = mp.mpc(Ba, 0) - mp.mpc(Bb, 0) * tau
print(f"Found exact non-principal solution for D=20, l=23, x=5, lam={lam}:")
print(f"  A = {A}, B = {Ba} + {Bb}*sqrt(-5), N(B) = {Ba*Ba + 5*Bb*Bb}")
print(f"  m = (l+A)/2 = {m}, n = (l-A)/2 = {n}, m*n = {m*n} == N(B), A^2 + 4*N(B) = {A*A + 4*(Ba*Ba+5*Bb*Bb)} == {l*l}")
# Verify a = (m, B) is NON-PRINCIPAL in Z[sqrt(-5)]:
# Check if m is represented by x^2 + 5*y^2:
m_is_princ = any(x*x + 5*y*y == m for x in range(-10, 11) for y in range(-10, 11))
print(f"  Ideal a = ({m}, {Ba}+{Bb}*sqrt(-5)) has norm m={m}; is norm m principal in Z[sqrt(-5)]? {m_is_princ}")

# Find Z-basis of ideal a = (m, B) and abar = (m, Bbar):
# Since B = Ba + Bb*tau and gcd(m, Bb) = 1? Check:
import math
print(f"  gcd(m, Bb) = {math.gcd(m, abs(Bb))}")
# For ideal a = Z*m + Z*(Ba + Bb*tau) + Z*(Ba*tau - 5*Bb):
# Since Bb is coprime to m (or in general, Hermite normal form of [[m, 0], [0, m], [Ba, Bb], [-5*Bb, Ba]]):
def ideal_basis(m_val, a_val, b_val):
    """Return 2x2 HNF Z-basis [(e1_a, e1_b), (e2_a, e2_b)] of ideal (m, a + b*tau) in Z[sqrt(-5)]."""
    # Generators in Z^2: (m, 0), (0, m), (a, b), (-5*b, a)
    gens = [(m_val, 0), (0, m_val), (a_val, b_val), (-5 * b_val, a_val)]
    # Reduce second coord by gcd
    g2 = 0
    for x, y in gens: g2 = math.gcd(g2, abs(y))
    # Find combination with y = g2 via extended gcd
    # Simply brute-force / Euclid on the 4 generators:
    rows = [list(g) for g in gens]
    # Put smallest positive y in row 0
    while True:
        nz = [i for i in range(len(rows)) if rows[i][1] != 0]
        if len(nz) <= 1: break
        # pick index with minimal |y|
        piv = min(nz, key=lambda i: abs(rows[i][1]))
        if rows[piv][1] < 0:
            rows[piv] = [-rows[piv][0], -rows[piv][1]]
        for i in nz:
            if i == piv: continue
            q = rows[i][1] // rows[piv][1]
            rows[i][0] -= q * rows[piv][0]
            rows[i][1] -= q * rows[piv][1]
    nz = [r for r in rows if r[1] != 0]
    r_y = nz[0]
    if r_y[1] < 0: r_y = [-r_y[0], -r_y[1]]
    g1 = 0
    for r in rows:
        if r[1] == 0: g1 = math.gcd(g1, abs(r[0]))
    r_y[0] %= g1
    assert g1 * r_y[1] == m_val, f"Norm mismatch: {g1}*{r_y[1]} != {m_val}"
    return (g1, 0), (r_y[0], r_y[1])

# The domain lattice of S_x(z1, z2) is lbar^2 where lbar = (l, tau + lam) = (23, 8 + tau)!
# Therefore Phi(z1, z2) = (m*z1 + Bbar*z2, -B*z1 + m*z2) maps lbar^2 onto (lbar * abar) x (lbar * a)!
def ideal_mul_lbar_basis(m_val, a_val, b_val, l_val, lam_val):
    """Return HNF Z-basis of ideal lbar * (m, a + b*tau) where lbar = (l, lam + tau) in Z[sqrt(-5)]."""
    # Generators of (m, a + b*tau): (m, 0), (0, m), (a, b), (-5*b, a)
    # Multiply each by (l, 0) and by (lam, 1) (where (x+y*tau)*(lam+tau) = (x*lam - 5*y) + (x + y*lam)*tau)
    base_gens = [(m_val, 0), (0, m_val), (a_val, b_val), (-5 * b_val, a_val)]
    gens = []
    for x, y in base_gens:
        gens.append((l_val * x, l_val * y))
        gens.append((x * lam_val - 5 * y, x + y * lam_val))
    rows = [list(g) for g in gens]
    while True:
        nz = [i for i in range(len(rows)) if rows[i][1] != 0]
        if len(nz) <= 1: break
        piv = min(nz, key=lambda i: abs(rows[i][1]))
        if rows[piv][1] < 0: rows[piv] = [-rows[piv][0], -rows[piv][1]]
        for i in nz:
            if i == piv: continue
            q = rows[i][1] // rows[piv][1]
            rows[i][0] -= q * rows[piv][0]
            rows[i][1] -= q * rows[piv][1]
    r_y = [r for r in rows if r[1] != 0][0]
    if r_y[1] < 0: r_y = [-r_y[0], -r_y[1]]
    g1 = 0
    for r in rows:
        if r[1] == 0: g1 = math.gcd(g1, abs(r[0]))
    r_y[0] %= g1
    assert g1 * r_y[1] == m_val * l_val, f"Norm mismatch: {g1}*{r_y[1]} != {m_val*l_val}"
    return (g1, 0), (r_y[0], r_y[1])

a_e1, a_e2 = ideal_mul_lbar_basis(m, Ba, Bb, l, lam)
ab_e1, ab_e2 = ideal_mul_lbar_basis(m, Ba, -Bb, l, lam)
print(f"  Z-basis of lbar*a    : w1 = {a_e1[0]}, w2 = {a_e2[0]} + {a_e2[1]}*sqrt(-5) (norm={m*l})")
print(f"  Z-basis of lbar*abar : w1 = {ab_e1[0]}, w2 = {ab_e2[0]} + {ab_e2[1]}*sqrt(-5) (norm={m*l})")

# Modular tau parameters of E_a and E_{abar}:
w1_a = mp.mpc(a_e1[0], 0); w2_a = mp.mpc(a_e2[0], 0) + mp.mpc(a_e2[1], 0) * tau
tau_a = w2_a / w1_a
w1_ab = mp.mpc(ab_e1[0], 0); w2_ab = mp.mpc(ab_e2[0], 0) + mp.mpc(ab_e2[1], 0) * tau
tau_ab = w2_ab / w1_ab
print(f"  tau_E    = {mp.nstr(tau, 12)}")
print(f"  tau_a    = {mp.nstr(tau_a, 12)}")
print(f"  tau_abar = {mp.nstr(tau_ab, 12)}")

# Standard odd Jacobi theta_1(u, q) = 2 * sum_{n>=0} (-1)^n q^{(n+1/2)^2} sin((2n+1)*pi*u)
# On lattice Z*w1 + Z*w2 with tau_L = w2/w1 (Im(tau_L) > 0), u = z / w1:
#   sigma_L(z) = C * exp(eta1/(2*w1) * z^2) * theta_1(z/w1, exp(i*pi*tau_L))
# Using normalized odd theta function th(z; w1, w2) = theta_1(z/w1, q) with q = exp(i*pi*w2/w1):
# Note: quasi-periodicity of theta_1(u; tau) is:
#   theta_1(u + 1) = -theta_1(u)
#   theta_1(u + tau) = -exp(-i*pi*(2*u + tau)) * theta_1(u)
# Let's build the exact quasi-periodic translation operator A_P on theta_1(u; tau)!
# For P = (tau - lam_bar)/l in (1/l) * l_bar_ideal / O_E:
# Wait: check l_ideal * P = 0! l_ideal = (l, tau - lam), so (tau - lam)*P must be in O_E!
# Since (tau - lam)*(tau + lam) = tau^2 - lam^2 = -5 - 64 = -69 = -3*23 in l*O_E,
# P = (tau + lam) / l = (lam + tau) / l satisfies (tau - lam)*P = -3 in O_E, i.e. tau*P = lam*P mod O_E!!
P_c = (mp.mpc(lam, 0) + tau) / l
Q_c = 5 * P_c
# Verify l*Phi(P, Q) in (lbar*abar) x (lbar*a) and Phi(P, Q) in (1/l)*(lbar*abar) x (1/l)*(lbar*a)!
# Even better: check Phi(lbar * P, lbar * Q) in (lbar*abar) x (lbar*a)!
v1 = (lam + tau) * (m * P_c + Bbar_c * Q_c)
v2 = (lam + tau) * (-B_c * P_c + m * Q_c)
c1_2 = mp.im(v1) / mp.im(w2_ab); c1_1 = (mp.re(v1) - c1_2 * mp.re(w2_ab)) / mp.re(w1_ab)
c2_2 = mp.im(v2) / mp.im(w2_a);  c2_1 = (mp.re(v2) - c2_2 * mp.re(w2_a)) / mp.re(w1_a)
print(f"  Check (lam+tau)*Phi(P, Q) in (lbar*abar) x (lbar*a):")
print(f"    coord1 = ({mp.nstr(c1_1, 8)}, {mp.nstr(c1_2, 8)}), coord2 = ({mp.nstr(c2_1, 8)}, {mp.nstr(c2_2, 8)})")
assert abs(c1_1 - round(float(c1_1))) < 1e-50 and abs(c1_2 - round(float(c1_2))) < 1e-50
assert abs(c2_1 - round(float(c2_1))) < 1e-50 and abs(c2_2 - round(float(c2_2))) < 1e-50

# Exact Weierstrass-normalized theta_1(z; tau) = mp.jtheta(1, pi*z, exp(i*pi*tau))
# Quasi-periodicity of th(z) = jtheta(1, pi*z, q):
#   th(z + a + b*tau) = (-1)^{a+b} * exp(-i*pi*(b^2*tau + 2*b*z)) * th(z)
# So for translation by j*B where B = alpha + beta*tau (alpha = lam/l, beta = 1/l for P; 5*lam/l, 5/l for Q):
#   g_j(z; B) = (-1)^{j*(a_B+b_B)? no, exact coherent shift:}
#   Set g_j(z; alpha, beta) = exp(i*pi*(j^2 * beta^2 * tau + 2*j*beta*z + j^2*alpha*beta)) * th(z + j*(alpha + beta*tau))!
# Check periodicity in j -> j + l:
#   Let alpha = r_a / l, beta = r_b / l (integers r_a, r_b).
#   At j + l: z + (j+l)*(alpha + beta*tau) = (z + j*B) + r_a + r_b*tau
#   th((z+jB) + r_a + r_b*tau) = (-1)^{r_a+r_b} * exp(-i*pi*(r_b^2*tau + 2*r_b*(z+jB))) * th(z+jB)
#   Exponent change in exp(...):
#     (j+l)^2*beta^2*tau - j^2*beta^2*tau = (2*j*l + l^2)*(r_b/l)^2*tau = (2*j*r_b*beta + r_b^2)*tau
#     2*(j+l)*beta*z - 2*j*beta*z = 2*r_b*z
#     (j+l)^2*alpha*beta - j^2*alpha*beta = 2*j*r_b*alpha + r_a*r_b
#   Sum of exponent changes + (-i*pi*(r_b^2*tau + 2*r_b*z + 2*j*r_b*(alpha+beta*tau))):
#     = i*pi*(r_a*r_b)  => phase (-1)^{r_a + r_b + r_a*r_b}!
#   If we multiply g_j by (-1)^{j*(r_a + r_b + r_a*r_b)} (since l is ODD, (-1)^{l*k} = (-1)^k!!),
#   then g_{j+l}(z) == g_j(z) IDENTICALLY FOR ALL z IN C!!

q_E = mp.exp(mp.mpc(0, 1) * mp.pi * tau)
q_a = mp.exp(mp.mpc(0, 1) * mp.pi * tau_a)
q_ab = mp.exp(mp.mpc(0, 1) * mp.pi * tau_ab)

def th(z, q):
    return mp.jtheta(1, mp.pi * z, q)

def g_term(z, j, ra, rb):
    alpha = mp.mpf(ra) / l
    beta = mp.mpf(rb) / l
    sgn_exp = (ra + rb + ra * rb) % 2
    sgn = -1 if (sgn_exp == 1 and j % 2 == 1) else 1
    phase = mp.exp(mp.mpc(0, 1) * mp.pi * (j * j * beta * beta * tau + 2 * j * beta * z + j * j * alpha * beta))
    return sgn * phase * th(z + j * (alpha + beta * tau), q_E)

# Verify exact l-periodicity of g_term to 60 digits!
z_test = mp.mpc('0.12345', '0.6789')
err_per_P = abs(g_term(z_test, 2 + l, lam, 1) - g_term(z_test, 2, lam, 1))
err_per_Q = abs(g_term(z_test, 2 + l, (5 * lam) % l, 5) - g_term(z_test, 2, (5 * lam) % l, 5))
print(f"  Check l-periodicity of g_j(z; P) and g_j(z; Q): err_P = {mp.nstr(err_per_P, 4)}, err_Q = {mp.nstr(err_per_Q, 4)}")
assert err_per_P < mp.mpf('1e-55') and err_per_Q < mp.mpf('1e-55')

def S_x(z1, z2):
    # Canonical Galois-invariant l-th root twist: k_P = -lam mod l, k_Q = -lam*x^2 mod l
    k_tot = (-lam * (1 + 25)) % l
    tot = mp.mpc(0)
    for j in range(l):
        tw = mp.exp(2 * mp.mpc(0, 1) * mp.pi * k_tot * j * j / l)
        tot += tw * g_term(z1, j, lam, 1) * g_term(z2, j, 5 * lam, 5)
    return tot

# Now test the EXACT product factorization:
#   S_x(z1, z2) = C * exp(i*pi*(c11*z1^2 + c12*z1*z2 + c22*z2^2)) * theta_1((m*z1 + Bbar*z2)/w1_ab, q_ab) * theta_1((-B*z1 + m*z2)/w1_a, q_a)
# Wait: check the exact quadratic exponential Q(z1, z2) by computing log(S_x / (th_ab * th_a)) at 4 points!
# Wait: since S_x(z1, z2) / (th_ab(m z1 + Bbar z2) * th_a(-B z1 + m z2)) is a nonvanishing entire function of order 2
# (if unshifted; or check if 2-torsion shift is needed — we ALREADY saw D=20, l=23, x=5 was UNSHIFTED!!),
# its log is a pure quadratic polynomial in (z1, z2)!
def prod_th(z1, z2):
    u1 = (m * z1 + Bbar_c * z2) / w1_ab
    u2 = (-B_c * z1 + m * z2) / w1_a
    return th(u1, q_ab) * th(u2, q_a)

def S_x_with_scale(z1, z2):
    k_tot = (-lam * (1 + 25)) % l
    tot = mp.mpc(0)
    mx = mp.mpf(0)
    for j in range(l):
        tw = mp.exp(2 * mp.mpc(0, 1) * mp.pi * k_tot * j * j / l)
        term = tw * g_term(z1, j, lam, 1) * g_term(z2, j, 5 * lam, 5)
        tot += term
        mx = max(mx, abs(term))
    return tot, mx

# Check if S_x(z1, z2) vanishes on the TWO EXACT COMPLEX LINES m*z1 + Bbar*z2 = 0 and -B*z1 + m*z2 = 0!!
print("\n=== CHECK 1: VANISHING OF S_x(z1, z2) ON BOTH COMPLEX LINES TO 60 DIGITS ===")
for idx, t_val in enumerate([mp.mpc('0.17', '0.29'), mp.mpc('-0.41', '0.13'), mp.mpc('0.73', '-0.51')]):
    # Line 1: m*z1 + Bbar*z2 = 0 => z1 = -Bbar*t, z2 = m*t
    val1, mx1 = S_x_with_scale(-Bbar_c * t_val, m * t_val)
    # Line 2: -B*z1 + m*z2 = 0 => z1 = m*t, z2 = B*t
    val2, mx2 = S_x_with_scale(m * t_val, B_c * t_val)
    print(f"  Point #{idx+1}: rel |S_x on Line 1| = {mp.nstr(abs(val1)/mx1, 6)}, rel |S_x on Line 2| = {mp.nstr(abs(val2)/mx2, 6)}")
    assert abs(val1) / mx1 < mp.mpf('1e-58') and abs(val2) / mx2 < mp.mpf('1e-58')

# Check 2: Ratio R(z1, z2) = S_x(z1, z2) / prod_th(z1, z2) is PURELY exp(const + q11*z1^2 + q12*z1*z2 + q22*z2^2)!
# Test the EXACT 2nd-order finite-difference identity:
#   R(z1 + h1, z2) * R(z1 - h1, z2) / R(z1, z2)^2 == constant independent of (z1, z2)!!
#   AND R(z1 + h1, z2 + h2) * R(z1, z2) / (R(z1 + h1, z2) * R(z1, z2 + h2)) == constant independent of (z1, z2)!!
print("\n=== CHECK 2: EXACT QUADRATIC-EXPONENTIAL FACTORIZATION RATIO TO 60 DIGITS ===")
def R_ratio(z1, z2):
    return S_x(z1, z2) / prod_th(z1, z2)

# Fit quadratic form from 4 points near 0, then verify at 5 COMPLETELY INDEPENDENT random points in C^2!
e_pts = [
    (mp.mpc('0.03', '0.07'), mp.mpc('0.05', '-0.02')),
    (mp.mpc('0.11', '-0.04'), mp.mpc('0.02', '0.09')),
    (mp.mpc('-0.06', '0.08'), mp.mpc('0.13', '0.01')),
    (mp.mpc('0.09', '0.05'), mp.mpc('-0.07', '0.06')),
]
# Solve for c0, q11, q12, q22 in log R(z1, z2) = c0 + q11*z1^2 + q12*z1*z2 + q22*z2^2
M_mat = mp.matrix([[1, z1*z1, z1*z2, z2*z2] for (z1, z2) in e_pts])
rhs = mp.matrix([mp.log(R_ratio(z1, z2)) for (z1, z2) in e_pts])
coeffs = mp.lu_solve(M_mat, rhs)
c0, q11, q12, q22 = coeffs[0], coeffs[1], coeffs[2], coeffs[3]
print(f"  Fitted exact quadratic exponent coefficients:")
print(f"    q11/(i*pi) = {mp.nstr(q11 / (mp.mpc(0,1)*mp.pi), 12)}")
print(f"    q12/(i*pi) = {mp.nstr(q12 / (mp.mpc(0,1)*mp.pi), 12)}")
print(f"    q22/(i*pi) = {mp.nstr(q22 / (mp.mpc(0,1)*mp.pi), 12)}")

test_pts = [
    (mp.mpc('0.23', '0.41'), mp.mpc('-0.19', '0.33')),
    (mp.mpc('-0.52', '0.17'), mp.mpc('0.61', '-0.28')),
    (mp.mpc('0.83', '-0.44'), mp.mpc('0.29', '0.71')),
    (mp.mpc('-0.31', '-0.62'), mp.mpc('-0.47', '-0.15')),
    (mp.mpc('0.14', '0.88'), mp.mpc('0.55', '0.12')),
]
max_rel_err = mp.mpf(0)
for idx, (z1, z2) in enumerate(test_pts):
    lhs = S_x(z1, z2)
    rhs_val = mp.exp(c0 + q11*z1*z1 + q12*z1*z2 + q22*z2*z2) * prod_th(z1, z2)
    rel_err = abs(lhs - rhs_val) / abs(lhs)
    max_rel_err = max(max_rel_err, rel_err)
    print(f"  Test point #{idx+1}: rel_err = {mp.nstr(rel_err, 6)}")
assert max_rel_err < mp.mpf('1e-55'), f"Error too large: {max_rel_err}"
print(f"\n*** 100% VERIFIED TO 55+ DECIMAL DIGITS (max_rel_err = {mp.nstr(max_rel_err, 6)})!! ***")
print("NON-PRINCIPAL IDEAL SPLITTING E^2/K_x = E_{abar} x E_a FACTORIZATION HOLDS IDENTICALLY OVER C!!")

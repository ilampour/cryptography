#!/usr/bin/env python3
"""
FAST EXACT DENSITY, INJECTIVITY, AND PARITY AUDIT FOR A^2 + 4*N_{O_E}(B) = l^2
Uses numpy vectorization (runs in < 1 second!).
"""
import math
import numpy as np

def is_prime(n):
    if n < 2: return False
    return all(n % d != 0 for d in range(2, math.isqrt(n) + 1))

def order_ops(D):
    if D % 4 == 3:
        K = (D + 1) // 4
        def conj(a, b): return (a + b, -b)
        def eval_mod(z, lam, m): return (z[0] + z[1] * lam) % m
        def roots_mod(m): return [k for k in range(m) if (k*k - k + K) % m == 0]
    else:
        K = D // 4
        def conj(a, b): return (a, -b)
        def eval_mod(z, lam, m): return (z[0] + z[1] * lam) % m
        def roots_mod(m): return [k for k in range(m) if (k*k + K) % m == 0]
    return conj, eval_mod, roots_mod

def count_splitting_x_fast(D, l):
    conj, eval_mod, roots_mod = order_ops(D)
    lams = roots_mod(l)
    if not lams:
        return None
    lam = lams[0]
    sols = []
    # Precompute all squares A^2 for odd A in [1, l-2]
    As = np.arange(1, l, 2, dtype=np.int64)
    A_sq = As * As
    # A^2 + Y^2 + D*b^2 = l^2 => Y^2 = l^2 - D*b^2 - A^2
    # Wait: even faster! Loop over b in [0, l // isqrt(D)] (for b=0, b>0 double with +-b)
    # and vectorize over Y!
    Bb = math.isqrt(l * l // D)
    l2 = l * l
    for b in range(-Bb, Bb + 1):
        rem_b = l2 - D * b * b
        if rem_b <= 0:
            continue
        Ymax = math.isqrt(rem_b)
        if D % 4 == 3:
            # Y = 2a + b => Y has same parity as b
            start = -Ymax if ((-Ymax - b) % 2 == 0) else -Ymax + 1
            Ys = np.arange(start, Ymax + 1, 2, dtype=np.int64)
            rem = rem_b - Ys * Ys
            mask = rem > 0
            Ys = Ys[mask]; rem = rem[mask]
            A_cand = np.sqrt(rem).astype(np.int64)
            # fix float rounding just in case
            ok = (A_cand * A_cand == rem)
            if np.any(ok):
                for Y_val, A_val in zip(Ys[ok].tolist(), A_cand[ok].tolist()):
                    a = (Y_val - b) // 2
                    if a == 0 and b == 0: continue
                    sols.append((A_val, (a, b)))
        else:
            # Y = 2a => Y even
            start = -Ymax if (Ymax % 2 == 0) else -(Ymax - 1)
            Ys = np.arange(start, Ymax + 1, 2, dtype=np.int64)
            rem = rem_b - Ys * Ys
            mask = rem > 0
            Ys = Ys[mask]; rem = rem[mask]
            A_cand = np.sqrt(rem).astype(np.int64)
            ok = (A_cand * A_cand == rem)
            if np.any(ok):
                for Y_val, A_val in zip(Ys[ok].tolist(), A_cand[ok].tolist()):
                    a = Y_val // 2
                    if a == 0 and b == 0: continue
                    sols.append((A_val, (a, b)))

    x_map = {}
    collisions = 0
    for (A, B) in sols:
        cb = conj(*B)
        cb_lam = eval_mod(cb, lam, l)
        assert cb_lam != 0
        x = (-A * pow(2 * cb_lam, -1, l)) % l
        if x in x_map:
            collisions += 1
            x_map[x].append((A, B))
        else:
            x_map[x] = [(A, B)]
    pure_Z = sum(1 for (A, (a, b)) in sols if b == 0)
    return len(sols), len(x_map), collisions, pure_Z

print(f"{'D':>6s} {'l':>6s} | {'#sols':>7s} {'#uniq_x':>7s} {'coll':>5s} {'pureZ':>5s} | {'frac=uniq/l':>11s} {'frac*sqrt(D)':>12s} {'frac*D':>10s}", flush=True)
print("-" * 86, flush=True)
for D in [3, 4, 7, 8, 11, 12, 15, 16, 19, 20, 23, 24, 27, 28, 31, 43, 67, 163, 251, 503, 1007]:
    l = max(503, 2 * D + 1)
    while not (is_prime(l) and pow((-D) % l, (l - 1) // 2, l) == 1):
        l += 1
    ns, nu, coll, pz = count_splitting_x_fast(D, l)
    frac = nu / (l - 1)
    print(f"{D:6d} {l:6d} | {ns:7d} {nu:7d} {coll:5d} {pz:5d} | {frac:11.6f} {frac*math.sqrt(D):12.4f} {frac*D:10.3f}", flush=True)

print("\n=== CHECKING SCALING WITH l FOR FIXED D = 23 (h=3), D = 163 (h=1), D = 1007 (h=30) ===", flush=True)
for D in [23, 163, 1007]:
    for l_start in [500, 1000, 2000, 4000, 8000]:
        l = l_start
        while not (is_prime(l) and pow((-D) % l, (l - 1) // 2, l) == 1):
            l += 1
        ns, nu, coll, pz = count_splitting_x_fast(D, l)
        frac = nu / (l - 1)
        print(f"D={D:4d} l={l:5d} | #sols={ns:5d} #uniq_x={nu:5d} coll={coll:4d} | frac={frac:.6f} frac*sqrt(D)={frac*math.sqrt(D):.4f}", flush=True)

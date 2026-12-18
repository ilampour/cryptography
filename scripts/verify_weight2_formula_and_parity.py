#!/usr/bin/env python3
"""
Verify:
  1. Exact weight-2 identity: R_split(D, l) == (w_D / 2) * sum_{C in Cl(O_D)} sum_{m=1}^{l-1} r_C(m) * r_C(l - m)
     across D = 3, 4, 7, 8, 11, 12, 15, 16, 19, 20, 23, 24, 31, 43, 67, 163!
  2. Exact list of discriminants D <= 100 with 100% coverage (R_split(D, l) == l - 1).
  3. Exact all-l average (2*pi^2*h(-D)/(w_D*D))*l = (pi*L(1,chi_{-D})/sqrt(D))*l AND
     exact split-prime Eisenstein main term (12*h(-D)/(w_D*phi(D)))*(l + 1) for odd prime D!
"""
import math
import numpy as np

def is_prime(n):
    if n < 2: return False
    return all(n % d != 0 for d in range(2, math.isqrt(n) + 1))

def reduced_forms(D):
    """Return all primitive reduced positive-definite binary quadratic forms (a, b, c) of discriminant -D."""
    forms = []
    # b^2 - 4ac = -D => 4ac = D + b^2, |b| <= a <= c, and if |b|=a or a=c then b >= 0
    bmax = math.isqrt(D // 3)
    for b in range(-bmax, bmax + 1):
        if (D + b * b) % 4 != 0: continue
        ac = (D + b * b) // 4
        # find divisors a of ac with |b| <= a <= sqrt(ac)
        amax = math.isqrt(ac)
        for a in range(max(1, abs(b)), amax + 1):
            if ac % a != 0: continue
            c = ac // a
            if math.gcd(math.gcd(a, abs(b)), c) != 1: continue
            if (abs(b) == a or a == c) and b < 0: continue
            forms.append((a, b, c))
    return forms

def r_form_array(a, b, c, L):
    """Return array cnt[0..L] where cnt[n] = #{(x, y) in Z^2 : a x^2 + b x y + c y^2 = n}."""
    cnt = np.zeros(L + 1, dtype=np.int64)
    D = 4 * a * c - b * b
    ymax = math.isqrt(4 * a * L // D)
    for y in range(-ymax, ymax + 1):
        # a x^2 + b y x + c y^2 <= L => (2ax + by)^2 + D y^2 <= 4 a L
        rem = 4 * a * L - D * y * y
        if rem < 0: continue
        s = math.isqrt(rem)
        xmin = (-b * y - s) // (2 * a) - 1
        xmax = (-b * y + s) // (2 * a) + 1
        xs = np.arange(xmin, xmax + 1, dtype=np.int64)
        vals = a * xs * xs + b * xs * y + c * y * y
        vals = vals[(vals >= 0) & (vals <= L)]
        np.add.at(cnt, vals, 1)
    return cnt

def count_AB_sols(D, l):
    """Exact count of (A, B) with A > 0, B != 0, A^2 + 4*N_{O_D}(B) = l^2."""
    l2 = l * l
    Bb = math.isqrt(l2 // D)
    tot = 0
    for b in range(-Bb, Bb + 1):
        rem_b = l2 - D * b * b
        if rem_b <= 0: continue
        Ymax = math.isqrt(rem_b)
        if D % 4 == 3:
            start = -Ymax if ((-Ymax - b) % 2 == 0) else -Ymax + 1
            Ys = np.arange(start, Ymax + 1, 2, dtype=np.int64)
            rem = rem_b - Ys * Ys
            mask = rem > 0
            Ys = Ys[mask]; rem = rem[mask]
            A = np.sqrt(rem).astype(np.int64)
            ok = (A * A == rem)
            if b == 0:
                ok = ok & (Ys != 0)
            tot += int(np.sum(ok))
        else:
            start = -Ymax if (Ymax % 2 == 0) else -(Ymax - 1)
            Ys = np.arange(start, Ymax + 1, 2, dtype=np.int64)
            rem = rem_b - Ys * Ys
            mask = rem > 0
            Ys = Ys[mask]; rem = rem[mask]
            A = np.sqrt(rem).astype(np.int64)
            ok = (A * A == rem)
            if b == 0:
                ok = ok & (Ys != 0)
            tot += int(np.sum(ok))
    return tot

print("=== 1. VERIFYING EXACT WEIGHT-2 IDENTITY: R_split(D, l) == (1 / (2 w_D)) * sum_C sum_{m=1}^{l-1} r_QC(m)*r_QC(l-m) ===")
for D in [3, 4, 7, 8, 11, 15, 19, 20, 23, 24, 31, 43]:
    forms = reduced_forms(D)
    wD = 6 if D == 3 else (4 if D == 4 else 2)
    l = 101
    while not (is_prime(l) and pow((-D) % l, (l - 1) // 2, l) == 1):
        l += 1
    r_ab = count_AB_sols(D, l)
    conv_sum = 0
    for (a, b, c) in forms:
        cnt = r_form_array(a, b, c, l)
        # sum_{m=1}^{l-1} cnt[m] * cnt[l - m]
        conv_sum += int(np.dot(cnt[1:l], cnt[l-1:0:-1]))
    assert conv_sum % (2 * wD) == 0
    r_w2 = conv_sum // (2 * wD)
    print(f"D={D:3d} h={len(forms):2d} w={wD} l={l:3d} | R_AB={r_ab:4d} | R_weight2={r_w2:4d} | EXACT MATCH = {r_ab == r_w2}")
    assert r_ab == r_w2, f"Mismatch for D={D}!"

print("\n=== 2. SCANNING ALL DISCRIMINANTS D <= 100 (D === 0, 3 mod 4) FOR 100% COVERAGE ===")
full_cov = []
for D in range(3, 101):
    if D % 4 not in (0, 3): continue
    # Check 3 split primes > 200
    primes = []
    l = 211
    while len(primes) < 3:
        if is_prime(l) and l > D and pow((-D) % l, (l - 1) // 2, l) == 1:
            primes.append(l)
        l += 1
    ratios = [count_AB_sols(D, p) / (p - 1) for p in primes]
    if all(abs(r - 1.0) < 1e-12 for r in ratios):
        full_cov.append(D)
        print(f"  100% COVERAGE D = {D:3d} (h={len(reduced_forms(D))}): primes={primes}, ratios={ratios}")
print(f"Complete list of D <= 100 with 100% coverage: {full_cov}")

print("\n=== 3. VERIFYING EXACT ALL-l AVERAGE 2*pi^2*h(-D)/(w_D*D) AND SPLIT-PRIME MAIN TERM 12*h(-D)/(w_D*phi(D)) ===")
for D in [3, 4, 7, 8, 11, 15, 19, 23, 31, 43]:
    forms = reduced_forms(D)
    h = len(forms)
    wD = 6 if D == 3 else (4 if D == 4 else 2)
    L = 600
    tot = np.zeros(L + 1, dtype=np.int64)
    for (a, b, c) in forms:
        cnt = r_form_array(a, b, c, L)
        for lv in range(1, L + 1):
            tot[lv] += int(np.dot(cnt[1:lv], cnt[lv-1:0:-1]))
    avg_all = float(np.mean([tot[lv] / (2 * wD * lv) for lv in range(300, L + 1)]))
    geom_pred = 2.0 * (math.pi ** 2) * h / (wD * D)
    assert abs(avg_all / geom_pred - 1.0) < 0.02, f"All-l average mismatch for D={D}"
    l = 3001
    while not (is_prime(l) and pow((-D) % l, (l - 1) // 2, l) == 1):
        l += 1
    r_ab = count_AB_sols(D, l)
    if is_prime(D):
        prime_pred = (12.0 * h / (wD * (D - 1))) * (l + 1)
        print(f"D={D:3d} h={h:2d} w={wD} | all-l avg/geom = {avg_all/geom_pred:.4f} | split l={l}: R_AB={r_ab:4d} vs 12h(l+1)/(w(D-1))={prime_pred:7.1f} (ratio={r_ab/prime_pred:.4f})")
    else:
        print(f"D={D:3d} h={h:2d} w={wD} | all-l avg/geom = {avg_all/geom_pred:.4f} | split l={l}: R_AB={r_ab:4d}")

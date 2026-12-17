#!/usr/bin/env python3
"""
ADVERSARIAL AUDIT #1:
  Check R_split(D, l) across ALL discriminants D <= 200 (D === 0, 3 mod 4),
  including 16 | D (D = 16, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192),
  odd conductors f_E = 3, 5, 7 (D = 27, 36, 45, 63, 75, 99, 100, 108, 147, 175),
  for BOTH l === 1 (mod 4) AND l === 3 (mod 4) splitting in O_{-D}!
  Look for ANY local obstruction where R_split(D, l) == 0 or abnormally small!
"""
import math
import numpy as np

def is_prime(n):
    if n < 2: return False
    return all(n % d != 0 for d in range(2, math.isqrt(n) + 1))

def count_AB_sols(D, l):
    l2 = l * l
    Bb = math.isqrt(l2 // D)
    tot = 0
    for b in range(-Bb, Bb + 1):
        rem_b = l2 - D * b * b
        if rem_b <= 0: continue
        Ymax = math.isqrt(rem_b)
        if D % 4 == 3:
            start = -Ymax if ((-Ymax - b) % 2 == 0) else -Ymax + 1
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

def reduced_class_number(D):
    cnt = 0
    bmax = math.isqrt(D // 3)
    for b in range(-bmax, bmax + 1):
        if (D + b * b) % 4 != 0: continue
        ac = (D + b * b) // 4
        for a in range(max(1, abs(b)), math.isqrt(ac) + 1):
            if ac % a != 0: continue
            c = ac // a
            if math.gcd(math.gcd(a, abs(b)), c) != 1: continue
            if (abs(b) == a or a == c) and b < 0: continue
            cnt += 1
    return cnt

print("=== ADVERSARIAL SCAN: ALL D <= 200 (D === 0, 3 mod 4), BOTH l === 1 mod 4 AND l === 3 mod 4 ===")
min_ratio = 1e9
min_case = None
zero_cases = []
for D in range(3, 201):
    if D % 4 not in (0, 3): continue
    h = reduced_class_number(D)
    for mod4 in (1, 3):
        # Check if (-D / l) == 1 is possible with l === mod4 (mod 4)
        # Note: if D is a perfect square (4, 16, 36, 64, 100, 144, 196), (-D/l) = (-1/l), so ONLY mod4=1 exists!
        sq = math.isqrt(D)
        if sq * sq == D and mod4 == 3: continue
        l = 1009
        while not (is_prime(l) and l % 4 == mod4 and pow((-D) % l, (l - 1) // 2, l) == 1):
            l += 1
            if l > 20000: break
        if l > 20000: continue
        r_ab = count_AB_sols(D, l)
        pred = 2 * math.pi * h * l / D
        ratio = r_ab / pred
        if r_ab == 0:
            zero_cases.append((D, mod4, l, h))
        if ratio < min_ratio:
            min_ratio = ratio
            min_case = (D, mod4, l, h, r_ab, pred, ratio)
        if D in (12, 16, 27, 28, 32, 36, 48, 64, 75, 96, 100, 108, 144, 192):
            print(f"  [NON-MAX] D={D:3d} (mod16={D%16:2d}) h={h:2d} l={l:4d} (mod4={mod4}) | R_AB={r_ab:4d} | 2pi*h*l/D={pred:6.1f} | ratio={ratio:.4f}")

print(f"\nZERO CASES FOUND: {zero_cases}")
print(f"WORST (MINIMUM) RATIO ACROSS ALL D <= 200: D={min_case[0]}, l={min_case[2]} (mod4={min_case[1]}), h={min_case[3]}, R_AB={min_case[4]}, pred={min_case[5]:.1f}, ratio={min_case[6]:.4f}")

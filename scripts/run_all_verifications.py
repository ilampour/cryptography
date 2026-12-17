#!/usr/bin/env python3
"""
Unified verification runner for the standalone `universal-cm-ecdlp` repository.
Runs all 7 Python/mpmath verification scripts (Theorems 1 & 2) and prints a summary table.
"""
import os, subprocess, sys, time

SCRIPTS_DIR = os.path.dirname(os.path.abspath(__file__))
SUITE = [
    ("Thm 2: 60-digit mpmath non-principal factorization", "verify_nonprincipal_mpmath60.py"),
    ("Thm 2: Blind end-to-end F_p/F_{p^k} CM ECDLP (13 curves)", "verify_universal_cm_ecdlp_e2e.py"),
    ("Thm 2: Exact weight-2 identity & Hayashida-Nishi scan", "verify_weight2_formula_and_parity.py"),
    ("Thm 2: Density & injectivity audit (D <= 1007, >20k sols)", "audit_ab_density_and_injectivity.py"),
    ("Thm 2: Zero local obstructions scan (D <= 200)", "audit_local_obstructions.py"),
    ("Thm 2: 3-point referee audit (r|m + 128-bit 3D LLL CRT)", "audit_referee_3points.py"),
    ("Thm 1: Low-space Batched Wiedemann CM ECDLP + 50-digit audit", "verify_theorem1_lowspace.py"),
]

print("=" * 88)
print("UNIVERSAL CM ECDLP — FULL REPRODUCIBLE VERIFICATION SUITE")
print("=" * 88)
all_ok = True
t_start = time.perf_counter()
for name, fname in SUITE:
    path = os.path.join(SCRIPTS_DIR, fname)
    t0 = time.perf_counter()
    res = subprocess.run([sys.executable, path], cwd=SCRIPTS_DIR, capture_output=True, text=True)
    dt = time.perf_counter() - t0
    ok = (res.returncode == 0)
    all_ok = all_ok and ok
    status = "PASS" if ok else "FAIL"
    print(f"[{status}] {name:62s} ({dt:5.2f}s)")
    if not ok:
        print(res.stdout[-800:])
        print(res.stderr[-800:])
print("=" * 88)
print(f"TOTAL: {'ALL 7/7 PASSED' if all_ok else 'SOME TESTS FAILED'} in {time.perf_counter() - t_start:.2f}s")
print("=" * 88)
sys.exit(0 if all_ok else 1)

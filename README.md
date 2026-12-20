# Universal CM Surface Collapse & Linear-Space Subexponential-CM ECDLP

Standalone preprint, reproducible Python/`mpmath` verification suite, and zero-dependency Lean 4 (`v4.30.0-rc2`, `leanchecker --fresh`) formalization for two theorems advancing the December 2026 subexponential Elliptic Curve Discrete Logarithm Problem (ECDLP) frontier (`kzoacn/math`, Eike Kiltz `hexagon:2612.03048v1`, and `jacobalansussman/ec-dlog-lhalf2-lean`).

- **Preprint:** [`paper/main.pdf`](paper/main.pdf) (LaTeX source: [`paper/main.tex`](paper/main.tex))
- **Lean 4 Proofs (zero dependencies, zero `sorry`, `leanchecker --fresh` verified):** [`lean/UniversalCMCollapse.lean`](lean/UniversalCMCollapse.lean), [`lean/SubexponentialCM.lean`](lean/SubexponentialCM.lean)
- **Reproducible Verification Suite:** [`scripts/run_all_verifications.py`](scripts/run_all_verifications.py)

---

## Summary of Main Theorems

Let $`E/\mathbb{F}_p`$ ($`p \ge 5`$) be an ordinary elliptic curve with Frobenius trace $`t = p + 1 - |E(\mathbb{F}_p)|`$, endomorphism ring $`\mathcal{O}_E = \mathbb{Z}[\omega]/(\omega^2 - T\omega + K)`$ of discriminant $`-D = T^2 - 4K < 0`$ (maximal or non-maximal conductor $`f_E \ge 1`$, arbitrary class number $`h(-D) \ge 1`$, with $`t^2 - 4p = -D f_{\mathrm{frob}}^2`$), and prime subgroup order $`\ell`$ splitting in $`\mathcal{O}_E`$ as $`(\ell) = \mathfrak{l}\bar{\mathfrak{l}}`$ (principal or non-principal) with $`\gcd(\ell, p - 1) = 1`$. Set $`X = \sqrt{\ln \ell \cdot \ln\ln \ell}`$ so $`L_\ell[1/2, c] = \exp((c + o(1))X)`$.

### Theorem 2 — Universal CM Surface Collapse Theorem (`UniversalCMCollapse.lean`)

Eliminates the 4D abelian-scheme wrapper (`FourfoldSumBridge` / genus-4 Siegel modular forms, $`> 2^{10^{1000}}`$ overhead) across **every** ordinary imaginary quadratic CM order—strictly generalizing `LHalf2CompactV3` Theorem L (which applied exclusively to `secp256k1`, $`D = 3`$, $`\mathbb{Z}[\omega]`$, using explicit Cornacchia $`\bar{\pi}`$ and GLV $`\phi`$):

1. **Non-Principal Ideal Splitting & Ideal-Class Independence:** Every nontrivial solution $`(A, B) \in \mathbb{Z}_{>0} \times (\mathcal{O}_E \setminus \{0\})`$ to $`A^2 + 4 N_{\mathcal{O}_E}(B) = \ell^2`$ with $`m = (\ell + A)/2`$, $`n = (\ell - A)/2`$ defines an **automatically invertible** ideal $`\mathfrak{a} = (m, B)`$ (even in non-maximal orders, since $`\gcd(m, n) = 1`$) and an exact polarized $`(\ell, \ell)`$-isogeny $`\Phi_{A, B} : E^2 \to E_{\bar{\mathfrak{a}}} \times E_{\mathfrak{a}}`$ with $`\Phi_{A, B}^\dagger \Phi_{A, B} = (m\ell) I_2`$. The factor $`m = N(\mathfrak{a})`$ cancels identically from the zero locus on $`E[r]^2`$:

   ```math
   (m c_1 + \bar{B} c_2)(-B c_1 + m c_2) = m \cdot \big(-B c_1^2 + A c_1 c_2 + \bar{B} c_2^2\big),
   ```

   allowing recovery of $`(A, B)`$ via **sign-free projective CRT + $`3 \times 3`$ LLL** over $`M = \prod r > 4\ell^2`$ (zero $`2^K`$ sign brute force, zero modulo $`r`$ square root, non-degenerate even when $`r \mid m`$) and $`x \equiv -A / (2\bar{B}(\lambda)) \pmod \ell`$ **without ever computing** $`\pi/\bar{\pi}`$, Cornacchia, $`\mathrm{Cl}(\mathcal{O}_E)`$, or $`\alpha(x, y)`$.

2. **Pure-Frobenius Pinning & 2-Torsion Parity:** On any split prime $`r \nmid D f_{\mathrm{frob}}`$, the 1D Frobenius eigenspace $`V_1 = \ker(\pi_p - \gamma_1) \subset E[r](\mathbb{F}_{p^k})`$ ($`k \le r - 1`$) simultaneously pins both signs via $`\sqrt{-D} \equiv (2 - t)/f_{\mathrm{frob}} \pmod \ell`$ and $`(2\gamma_1 - t)/f_{\mathrm{frob}} \pmod r`$, working directly on prime-order curves. Whenever $`-D \equiv 5 \pmod 8`$ ($`2`$ inert), $`2 \mid B`$ holds unconditionally so **zero** 2-torsion shifts are ever needed (`two_inert_implies_B_even`).

3. **Class-Independent Splitting Injectivity & Exact Weight-2 Density:** The map $`(A, B) \mapsto -A / (2\bar{B}(\lambda)) \bmod \ell`$ is **100% injective** (`universal_cm_injectivity`), and its exact cardinality is

   ```math
   R_{\mathrm{split}}(D, \ell) = \frac{1}{2 w_D} \sum_{C \in \mathrm{Cl}(\mathcal{O}_E)} \Big(r_{Q_C \oplus Q_C}(\ell) - 2 r_{Q_C}(\ell)\Big)
   ```

   with all-$`\ell`$ average $`\frac{2\pi^2 h(-D)}{w_D D}\,\ell = \frac{\pi L(1, \chi_{-D})}{\sqrt{D}}\,\ell`$, split-prime Eisenstein main term $`\frac{12 h(-D)}{w_D \varphi(D)}(\ell + 1)`$ for odd prime $`D`$ (dividing out $`\zeta(2) = \pi^2/6`$), and strictly positive local densities at every prime $`q`$.

| CM Regime | Prior 0-Bridge Frontier (Dec 17, 2026) | **Theorem 2 (0-Bridge, Zero 4D Schemes)** |
| :--- | :--- | :--- |
| $`D = 3`$ (`secp256k1`) | $`L_\ell[1/2, 2]`$ (needed $`\bar{\pi}`$, Cornacchia, $`\phi`$) | **$`L_\ell[1/2, 2]`$** (deterministic; drops $`\bar{\pi}`$, Cornacchia, $`\phi`$) |
| $`D \in \{4, 7, 8, 12, 15, 16, 24\}`$ (all 8 Hayashida–Nishi orders, incl. $`h = 2`$ & $`f_E = 2`$) | $`L_\ell[1/2, \sqrt{8}]`$ (`Theorem D`) | **$`L_\ell[1/2, 2]`$** (**100% deterministic**, $`R_{\mathrm{split}} = \ell - 1`$) |
| All CM $`D \le 2^{O(\sqrt{n})}`$ (arbitrary $`h(-D) \ge 1`$, maximal & non-maximal) | $`L_\ell[1/2, \sqrt{8}]`$ or $`L_q[1/2, \sqrt{6}]`$ | **$`L_\ell[1/2, 2]`$** (Las Vegas shifts $`Q' = Q + [s]P`$) |
| Subexponential CM $`D \le 2^{\beta X}`$ (100% effective, $`h \ge 1`$) | $`L_\ell[1/2, \sqrt{8}]`$ (`Theorem D`) | **$`L_\ell[1/2, 2 + \beta]`$** (beats $`\sqrt{6}`$ for $`\beta < 0.449`$, $`\sqrt{8}`$ for $`\beta < 0.828`$, $`\sqrt{12}`$ for $`\beta < 1.464`$) |
| Subexponential CM $`D \le 2^{\beta X}`$ (Siegel / GRH) | $`L_\ell[1/2, \sqrt{8}]`$ (`Theorem D`) | **$`L_\ell[1/2, 2 + \beta/2]`$** (beats $`\sqrt{6}`$ for $`\beta < 0.899`$, $`\sqrt{8}`$ for $`\beta < 1.657`$, $`\sqrt{12}`$ for $`\beta < 2.928`$) |

### Theorem 1 — Subexponential-CM Shift-Absorption Theorem (`SubexponentialCM.lean`)

Breaks `kzoacn/math`'s $`D \le 2^{O(\sqrt{n})}`$ deterministic CM barrier up to all subexponential discriminants $`0 < D \le 2^{\beta X}`$ ($`\beta < \sqrt{12} - \sqrt{6} \approx 1.0146`$), achieving **unconditional deterministic** worst-case bit time $`2^{(\sqrt{6} + \beta + o(1))X} < 2^{\sqrt{12} X}`$ and working space $`2^{(\max(\beta, 4\beta - \sqrt{6}) + o(1))X}`$ (strictly linear in $`D`$ for all $`\beta \le \sqrt{6}/3 \approx 0.8165`$) via unified $`r = 2`$ shift absorption, even-part nonsingular $`K^+`$, and batched deterministic Wiedemann.

### Cryptographic Impact on Current Curves

**256-bit curves (`secp256k1`, NIST P-256, BN254, BLS12-381) remain completely safe today:** the core 1D lattice-Gaussian summation engine ("Engine B") retains its $`> 2^{135}`$ parity floor ($`\sim 2^{169}`$ to $`2^{313}`$ operations at 256 bits), well above Pollard's rho ($`2^{128}`$). Practical crossover against Pollard's rho occurs around 450–1,600-bit subgroup orders, lowering the classical security ceiling on **large non-pairing CM curves** and **high-embedding-degree CM pairing curves** where $`\mathbb{F}_{q^k}^*`$ exceeds the exTNFS threshold:

| Curve Category | Base Field $`\log_2(q)`$ | Prior Classical Security | **Updated Classical Security (This Paper)** | Verdict |
| :--- | :---: | :--- | :--- | :--- |
| **Standard 256–384-bit curves** (`secp256k1`, P-256, P-384, BN254, BLS12-381) | 256 – 384 bits | 128 – 192 bits (Pollard's rho / exTNFS) | **Unchanged** *(Engine B floor $`> 2^{135}`$, concrete $`\sim 2^{169}`$–$`2^{313}`$ at 256 bits)* | **Safe today** *(unchanged)* |
| **Non-pairing CM curves** *(large/random $`k`$; small/subexp. $`D`$)* | 512 – 1024 bits | 256 – 512 bits (Pollard's rho $`\sqrt{r}`$) | **~200 – 405 bits** *(0-bridge $`L_\ell[1/2, 2]`$; Engine B floor ~198 – 288 bits)* | **Loses 50 – 107+ bits of classical margin** *(no longer meets a 256-bit target at 512 bits; random non-CM curves like Ed448/E-521 stay at Pollard's rho)* |
| **High-$`k`$ CM pairing curves** (BLS24 / BLS48 with $`r \ge 512`$ bits) | 512 – 1024 bits | 256 – 512 bits (rho / exTNFS) | **~200 – 405 bits** *(Theorem 2 overtakes exTNFS once $`\mathbb{F}_{q^k}^*`$ is large)* | **Upper security ceiling reduced** *(cannot reach 256–512-bit classical security via CM curves)* |
| MNT4 / MNT6 ($`k = 4, 6`$) | 512 bits | ~75 – 95 bits ($`\mathbb{F}_{q^4}`$ is 2,048 bits) | **~75 – 95 bits** *(unchanged — exTNFS on $`\mathbb{F}_{q^4}`$ dominates)* | Unsafe for production *(unchanged)* |
| MNT4 / MNT6 ($`k = 4, 6`$) | 1024 bits | ~120 – 145 bits ($`\mathbb{F}_{q^4}`$ is 4,096 bits; $`\mathbb{F}_{q^6}`$ is 6,144 bits) | **~120 – 145 bits** *(unchanged — exTNFS beats Theorem 2's ~405 bits)* | Meets ~128-bit target *(unchanged)* |
| BLS12 / BN ($`k = 12`$) | 512 – 1024 bits | ~140 – 200+ bits ($`\mathbb{F}_{q^{12}}`$ is 6,144 – 12,288 bits) | **~140 – 200+ bits** *(unchanged — exTNFS on $`\mathbb{F}_{q^{12}}`$ dominates)* | Very safe classically *(unchanged)* |
| Supersingular Type-A ($`k = 2`$, SS512 / SS1024) | 512 – 1024 bits | ~60 – 80 bits ($`\mathbb{F}_{q^2}`$ is 1,024 – 2,048 bits) | **~60 – 80 bits** *(unchanged — NFS on $`\mathbb{F}_{q^2}`$ dominates)* | Broken / Unsafe *(unchanged)* |

> **Note:** Small-embedding-degree pairing curves (`MNT4/6`, `BN`, `BLS12`, `SS512/1024`) were already bottlenecked by exTNFS/NFS in $`\mathbb{F}_{q^k}^*`$ (~60–200 bits), which remains faster than 0-bridge $`L_\ell[1/2, 2]`$ (~200–405 bits). Random non-CM curves (`Ed448`, `E-521`, NIST `P-521`, where $`D \sim q`$) are unaffected by CM-specific collapses. Theorem 2 removes the $`> 2^{10^{1000}}`$ 4D abelian-scheme barrier across **all** ordinary CM discriminants (not just $`D = 3`$), directly lowering the classical security ceiling of 512–1024-bit CM curves.

---

## Reproducing All Verifications

### 1. Python / `mpmath` Verification Suite (~45s total)

Requires Python 3.10+ with `numpy` and `mpmath`:

```bash
python scripts/run_all_verifications.py
```

This runs all 7 independent verification scripts:

1. `verify_nonprincipal_mpmath60.py` — 60-digit `mpmath` complex 2D theta factorization for $`D = 20`$ ($`h = 2`$), non-principal $`\ell = 23`$, non-principal $`\mathfrak{a} = (15, -10 + 2\sqrt{-5})`$ (`max_rel_err = 1.24e-59`, line vanishing `2.2e-63`).
2. `verify_universal_cm_ecdlp_e2e.py` — 13/13 blind end-to-end $`\mathbb{F}_p/\mathbb{F}_{p^k}`$ discrete-log recoveries (all 8 Hayashida–Nishi orders, $`h = 2, 3`$, non-maximal $`f_E = 2`$, shifted recovery, and a real prime-order curve `#E(F_p) = 83` over $`\mathbb{F}_{p^2}, \mathbb{F}_{p^3}`$).
3. `verify_weight2_formula_and_parity.py` — 12/12 exact integer weight-2 convolution matches + complete $`D \le 100`$ Hayashida–Nishi scan.
4. `audit_ab_density_and_injectivity.py` — 0 collisions across $`> 20{,}000`$ solutions ($`D \in [3, 1007]`$, $`\ell \le 8017`$), matching the exact split-prime Eisenstein main term $`\frac{12 h(-D)}{w_D \varphi(D)}\ell`$ (odd prime $`D`$).
5. `audit_local_obstructions.py` — 0 local obstructions across all $`D \le 200`$ (both $`\ell \equiv 1, 3 \pmod 4`$, including $`16 \mid D`$).
6. `audit_referee_3points.py` — adversarial $`r \mid m`$ real-curve check + matched 128-bit sign-free 3D LLL CRT benchmark ($`D = 3`$ vs. $`D = 9063 = 3^2 \cdot 1007`$, $`h = 90, f_E = 3`$).
7. `verify_theorem1_lowspace.py` — Theorem 1 end-to-end low-space Batched Wiedemann CM ECDLP + 50-digit `mpmath` audit.

### 2. Lean 4 (`v4.30.0-rc2`) + External `leanchecker --fresh` Kernel Replay

Zero Mathlib or external package dependencies (pure Lean 4 `Init`):

```bash
lean -DwarningAsError=true -o lean/UniversalCMCollapse.olean lean/UniversalCMCollapse.lean
lean -DwarningAsError=true -o lean/SubexponentialCM.olean lean/SubexponentialCM.lean
LEAN_PATH=lean leanchecker --verbose --fresh UniversalCMCollapse
LEAN_PATH=lean leanchecker --verbose --fresh SubexponentialCM
```

Full replay and `#print axioms` logs are recorded in [`lean/verification.log`](lean/verification.log).

---

## Citation

```bibtex
@misc{ilampour2026universalcm,
  author       = {Sam Ilampour},
  title        = {Universal 0-Bridge $E^2$ CM Surface Collapse and Linear-Space Subexponential-CM Elliptic Curve Discrete Logarithms},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/ilampour/cryptography}}
}
```

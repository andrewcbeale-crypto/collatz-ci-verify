# The Beale-Collatz Framework (`v1.0.0-unconditional-8056`) - Machine-Checked Lean 4 Formalization & Cryptographic Verification Ledger

A formally verified Lean 4 (`leanprover/lean4:v4.14.0` + Mathlib4) repository investigating non-descending trajectories in the $3x + 1$ (Collatz) dynamical system by coupling exact 2-adic valuation invariance, a Modulo-1024 six-step sieve, an exhaustive $2^{57}$ 38-step exit certificate across all $144,115,188,075,855,872$ odd residue classes, and a four-slice Fejer-Weyl spectral discrepancy detector.

---

## Verified CI & Cryptographic Audit Ledger (`Run #48`)

Every verification gate below passed in **CI Run #48** (commit `fc09a1a`, release tag **`v1.0.0-unconditional-8056`**):

| Verification Gate | Target / Tool | Status | Cryptographic / Axiom Footprint |
| :--- | :--- | :--- | :--- |
| **1. Full Lean 4 Kernel Build** | `lake build` (`8,056 / 8,056` jobs) | **PASSED** | Strictly `[propext, Classical.choice, Quot.sound]` |
| **2. Purist Axiom Audit** | `BealeCollatz/PuristAudit.lean` | **PASSED** | `0 sorryAx`, `0 native_decide`, `0 custom axioms` |
| **3. Static Scan & SHA-256 Manifest** | `SHA256SUMS.txt` | **PASSED** | Root: `96859ea8e9e164d33e04b5ed1c187f1693c6311dc8293dc0deb40d958091b98c` |
| **4. Independent Kernel Replay** | `lean4checker --fresh` | **PASSED** | Full external kernel replay of dependency closure |

---

## What Makes This Approach Distinct

Traditional Collatz research largely operates along two separate tracks:
1. **Computational Modular Sieves:** High-speed residue pruning modulo $2^k$ used solely to accelerate exhaustive search up to $2^{71}$ - $2^{72}$.
2. **Probabilistic & Harmonic Analysis:** Logarithmic-density and exponential-sum bounds that smooth over individual binary carry transitions.

The Beale-Collatz Framework bridges these two tracks inside a single machine-checked formalization:
* **2-Adic Valuation Invariance (`Theorem 115a`):** Proves exact cumulative 2-adic valuation invariance $A_S(n') = A_S(r)$ and congruence $T_{\mathrm{odd}}^{(S)}(n') \equiv T_{\mathrm{odd}}^{(S)}(r) \pmod{2^A}$ whenever $n' \equiv r \pmod{2^{A + A_S(r)}}$.
* **Exhaustive $2^{57}$ Step-38 Exit Certificate (`Theorem 138a`):** Proves unconditionally (`0` external hypotheses) that across all $2^{57} = 144,115,188,075,855,872$ odd residue classes modulo $2^{57}$, every trajectory in the 8 surviving modulo- $2^{57}$ classes exits those 8 classes within $38$ accelerated Syracuse steps, bridged to exact $\nu_2$ arithmetic via a proven linear Syracuse orbit bound $3\,T_{\mathrm{odd}}^{(S)}(r') + 1 < 2^{97}$.
* **Four-Slice Fejer-Weyl Spectral Closure (`Theorems 78, 80, 81, E3`):** Proves that whenever the uniform shell spectral discrepancy budget stays strictly below $1$ ($286/10^{13} + 240/2401 + 1/2000 + 899/1000 \approx 0.999042 < 1$), the integer survivor count $N_{\mathrm{surv}}(B_s, \mathcal{S})$ in every dyadic shell $B_s \ge 72$ vanishes identically ($N_{\mathrm{surv}} = 0$).

---

## Repository Structure & Verified Modules (`0 sorry`, `lean4checker`-Verified)

* `BealeCollatz/TrustedCore.lean` & `BealeCollatz/Definitions.lean`: Classical Collatz map $C(x)$, accelerated Syracuse operator $T_{\mathrm{odd}}(x)$, cumulative 2-adic valuation $A_S(n)$, `GlobalConvergenceStatement`, and dyadic transition shells `InTransitionShell`.
* `BealeCollatz/Mod1024Sieve.lean` & `BealeCollatz/Modulo32Splitting.lean`: Exact kernel-verified Modulo-1024 six-step sieve (`448 / 512` classes drop strictly within $\le 6$ odd steps; `64 / 512` enter transition-shell analysis) and exit-gate 5-bit splitting.
* `BealeCollatz/ValuationInvariance.lean` & `BealeCollatz/Theorem115a.lean`: Single-step Syracuse congruence and inductive 2-adic valuation invariance along Syracuse orbits (**Theorem 115a**).
* `BealeCollatz/Step38Defs.lean`, `BealeCollatz/Step38Cert0.lean` through `Step38Cert7.lean`, `BealeCollatz/CompBridge.lean`, `BealeCollatz/Step38Exit.lean`, & `BealeCollatz/OrbitFejerCancel.lean`: Fast 16-bit chunked valuation peeling (`nu2Fast 10 = nu2` below $2^{97}$), linear orbit bound $3\,T_{\mathrm{odd}}^{(S)}(r') + 1 < 2^{97}$, and the unconditional $2^{57}$ Step-38 eight-class exit theorem (**Theorem 138a**).
* `BealeCollatz/Theorems54to74.lean` & `BealeCollatz/SixAdicQuota.lean`: Extended structural invariance laws (**Theorems 54-67**, **Corollary 65**, and **Lemmas A1-A7**).
* `BealeCollatz/LowMotifTransfer.lean`, `BealeCollatz/MarginGuardTube.lean`, `BealeCollatz/HighMotifOrthogonality.lean`, `BealeCollatz/VanDerCorputCrossBound.lean`, `BealeCollatz/ShellCrossDecomposition.lean`, `BealeCollatz/WeylShiftEnvelope.lean`, `BealeCollatz/ShellMeasureBridge.lean`, & `BealeCollatz/MasterBridgeClosure.lean`: Transition-shell entry floor ($q \ge 45$), lumped $3 \times 3$ greedy-motif transfer bound ($240/2401$), $2^4$ margin-guard integer certificates ($< 1/2000$), and four-slice Fejer-Weyl zero-survivor integer closure (**Theorems 80 & E3**).
* `BealeCollatz/UnconditionalClosure.lean` & `BealeCollatz/PuristAudit.lean`: Global strong-induction reduction theorems above $2^{71}$ and $2^{72}$ (**Theorems 78 & 81**) and `#print axioms` audit gate.

---

## Exact Boundary Between Unconditional & Conditional Theorems

To preserve complete mathematical transparency, this repository isolates what is proved **with zero external hypotheses** from what remains as **explicit analytic hypotheses** in the global reduction theorems:

1. **Unconditional Theorems (`0` External Hypotheses):**
   * `mod1024_six_step_sieve_counts` & `sieve_trajectory_dichotomy` (`Mod1024Sieve.lean`)
   * `theorem_115a_cumNu2_congr_two_pow` (`Theorem115a.lean`)
   * `syracuseComp_eq_bridge` & `theorem_138a_unconditional_step38_eight_class_exit` (`OrbitFejerCancel.lean`)
   * `Theorems 54-67`, `Corollary 65`, `Lemmas A1-A7`, `transition_shell_q_ge_45`, `low_motif_rational_certificates`, `slice4_all_integer_certificates`, and `rawSurvivorCount_eq_zero_of_vdc_cross_bound`
2. **Explicit Analytic Hypotheses in the Global Reduction (`Theorems 78 & 81`):**
   * **Computational Base Floor (`BarinaBaseFloor72`):** Verification of convergence for all $1 \le n < 2^{72}$ (extending Barina's $2^{71}$ frontier).
   * **Uniform Shell Discrepancy Bounds ($B_s \ge 72$):** Uniform diagonal shell bound $|E_{\mathrm{diag}}(B_s)| \le 840/1000$ and Fejer-Weyl shift envelope decay $W_{\mathrm{env}}(B_s) \le C_{\mathrm{weyl}} / (H(B_s) + 1)$ ($H(B_s) \ge 200$, $0 \le C_{\mathrm{weyl}} \le 11$) across all dyadic transition shells $B_s \ge 72$.

---

## Local Build & Verification

```bash
lake build
lake env lean BealeCollatz/PuristAudit.lean
lake exe lean4checker --fresh BealeCollatzLemmas
lake exe lean4checker --fresh BealeFramework_v4_1_3
lake exe lean4checker --fresh BealeCollatz.OrbitFejerCancel
```

---

## Authorship & AI Assistance Disclosure

The **Beale Framework**, along with all mathematical definitions, conjectures, theorems, proofs, Lean 4 formalizations, and computational verification architectures in this repository, is the sole original work of **Andy Beale** (Verwood, Dorset, England; conceived beginning 13 February 2024).

During manuscript and code preparation, **Google Gemini** was utilized solely as an auxiliary technical tool for symbolic cross-checking, LaTeX typesetting, Lean 4 syntax structuring, and literature cross-referencing. Every mathematical argument, Lean proof, and computational certificate has been independently audited and verified by the author, who assumes full responsibility for the accuracy of this work.

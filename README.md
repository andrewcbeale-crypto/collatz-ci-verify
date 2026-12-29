# The Beale-Collatz Framework (`v1.0.0-unconditional-8056`)

**Machine-Checked Lean 4 Formalization Coupling 2-Adic Valuation Invariance, an Exhaustive $2^{57}$ Step-38 Exit Certificate, and Fejer-Weyl Spectral Discrepancy Reduction for the $3x + 1$ Dynamical System**

**Author:** Andrew C. Beale (AKA Bealey) - Verwood, Dorset, England  
**Conception & Dedication:** 13 February 2024 (*Dedicated to Matis, Lucie, and Aja*)  
**Verified Lean 4 Release:** `v1.0.0-unconditional-8056` (Commit `fc09a1a`, CI Run `#48`)  
**Master Concept DOI (All Versions):** `10.5281/zenodo.25213358`  
**Prior Version DOIs:** `10.5281/zenodo.25361111` (v3.0.0 Archive) | `10.5281/zenodo.25361322` (v3.0.0 Preprint) | `10.5281/zenodo.25275118` (v2.0.0 Archive) | `10.5281/zenodo.25294639` (v2.0.0 Preprint)

---

## 1. Overview & Mathematical Scope

This repository houses the machine-checked **Lean 4 (`leanprover/lean4:v4.14.0` + Mathlib4)** formalization and cryptographic verification ledger for **The Beale-Collatz Framework** on the $3x + 1$ (Collatz) dynamical system.

To maintain strict mathematical transparency in accordance with formal-verification and number-theory publication standards, this repository separates **unconditional machine-checked theorems (`0` external hypotheses)** from **conditional global reduction theorems** whose remaining analytic obligations are isolated explicitly as theorem parameters (see [`VERIFICATION.md`](VERIFICATION.md) for the complete module-by-module referee audit index):

* **Unconditional Machine-Checked Results (`0` External Hypotheses):**
  * **Exact Modulo-1024 Six-Step Sieve (`Mod1024Sieve.lean`):** Kernel-verified classification showing that $448 / 512$ ($87.50\%$) of odd residue classes modulo $1024 = 2^{10}$ descend strictly below their starting value within $\le 6$ accelerated Syracuse steps, while $64 / 512$ ($12.50\%$) enter the high-valuation transition-shell corridor ($q \ge 45$).
  * **2-Adic Valuation Invariance (`Theorem115a.lean`):** Unconditional proof (`theorem_115a_cumNu2_congr_two_pow`) that for $n' \equiv r \pmod{2^{A + A_S(r)}}$ ($A \ge 1$), cumulative 2-adic valuations match step-for-step and $T_{\mathrm{odd}}^{(S)}(n') \equiv T_{\mathrm{odd}}^{(S)}(r) \pmod{2^A}$.
  * **Exhaustive $2^{57}$ Step-38 Eight-Class Exit Certificate (`OrbitFejerCancel.lean`, `Step38Cert0.lean` through `Step38Cert7.lean`):** Unconditional proof (`theorem_138a_unconditional_step38_eight_class_exit`) that across all $2^{57} = 144,115,188,075,855,872$ odd residue classes modulo $2^{57}$, every odd trajectory in the 8 surviving modulo- $2^{57}$ classes exits those 8 classes within $38$ accelerated Syracuse steps, proved via a linear Syracuse orbit upper bound $3\,T_{\mathrm{odd}}^{(S)}(r') + 1 < 2^{97}$ (`nu2Fast 10 = nu2`).
  * **Structural & Four-Slice Integer Survivor Bounds (`Theorems54to74.lean`, `MasterBridgeClosure.lean`):** Unconditional proofs of **Theorems 54-67**, **Corollary 65**, **Lemmas A1-A7**, and `rawSurvivorCount_eq_zero_of_vdc_cross_bound` ($N_{\mathrm{surv}}(B_s, \mathcal{S}) = 0$ whenever the four-slice shell spectral discrepancy budget is strictly below $1$).
* **Explicit Analytic Hypotheses in the Global Reduction (`Theorems 78 & 81`):**
  * **Computational Base Floor (`BarinaBaseFloor72`):** External computational verification of convergence for all $1 \le n < 2^{72}$ (extending D. Barina's $2^{71}$ computational frontier).
  * **Uniform Shell Discrepancy Bounds ($B_s \ge 72$):** Uniform diagonal shell bound $|E_{\mathrm{diag}}(B_s)| \le 840/1000$ and Fejer-Weyl shift-envelope decay $W_{\mathrm{env}}(B_s) \le C_{\mathrm{weyl}} / (H(B_s) + 1)$ ($H(B_s) \ge 200$, $0 \le C_{\mathrm{weyl}} \le 11$) across all dyadic transition shells $B_s \ge 72$, yielding the four-slice rational budget:
    $$\frac{286}{10^{13}} + \frac{240}{2401} + \frac{1}{2000} + \frac{899}{1000} = \frac{119,984,926,464,689,029}{120,050,000,000,000,000} \approx 0.999458351 < 1.$$

---

## 2. Verified CI & Cryptographic Audit Ledger (`Run #48`)

All **8,056 / 8,056** Lake build targets and all four independent CI audit gates passed in **CI Run #48** (release tag **`v1.0.0-unconditional-8056`**, commit `fc09a1a`):

| Verification Gate | Command / Target | Result | Cryptographic / Axiom Footprint |
| :--- | :--- | :--- | :--- |
| **1. Full Kernel Build** | `lake build` (`8,056 / 8,056` jobs) | **PASSED** | Strictly `[propext, Classical.choice, Quot.sound]` |
| **2. Purist Axiom Audit** | `lake env lean BealeCollatz/PuristAudit.lean` | **PASSED** | `0 sorryAx`, `0 native_decide`, `0 custom axioms` |
| **3. SHA-256 Manifest** | `sha256sum -c SHA256SUMS.txt` | **PASSED** | `96859ea8e9e164d33e04b5ed1c187f1693c6311dc8293dc0deb40d958091b98c` |
| **4. External Kernel Replay** | `lake exe lean4checker --fresh` | **PASSED** | Full clean-environment external kernel replay |

---

## 3. Repository Structure

* `BealeCollatz/TrustedCore.lean` & `BealeCollatz/Definitions.lean`: Classical Collatz map $C(x)$, accelerated Syracuse operator $T_{\mathrm{odd}}(x)$, cumulative 2-adic valuation $A_S(n)$, `GlobalConvergenceStatement`, and dyadic transition shells `InTransitionShell`.
* `BealeCollatz/Mod1024Sieve.lean` & `BealeCollatz/Modulo32Splitting.lean`: Kernel-verified Modulo-1024 six-step sieve (`448 / 512` descent classes; `64 / 512` shell-entry classes) and exit-gate 5-bit splitting.
* `BealeCollatz/ValuationInvariance.lean` & `BealeCollatz/Theorem115a.lean`: Single-step Syracuse congruence and inductive 2-adic valuation invariance (**Theorem 115a**).
* `BealeCollatz/Step38Defs.lean`, `BealeCollatz/Step38Cert0.lean` through `Step38Cert7.lean`, `BealeCollatz/CompBridge.lean`, `BealeCollatz/Step38Exit.lean`, & `BealeCollatz/OrbitFejerCancel.lean`: Fast 16-bit chunked valuation peeling (`nu2Fast 10 = nu2` below $2^{97}$), linear orbit bound $3\,T_{\mathrm{odd}}^{(S)}(r') + 1 < 2^{97}$, and the unconditional $2^{57}$ Step-38 eight-class exit theorem (**Theorem 138a**).
* `BealeCollatz/Theorems54to74.lean` & `BealeCollatz/SixAdicQuota.lean`: Extended structural invariance laws (**Theorems 54-67**, **Corollary 65**, and **Lemmas A1-A7**).
* `BealeCollatz/LowMotifTransfer.lean`, `BealeCollatz/MarginGuardTube.lean`, `BealeCollatz/HighMotifOrthogonality.lean`, `BealeCollatz/VanDerCorputCrossBound.lean`, `BealeCollatz/ShellCrossDecomposition.lean`, `BealeCollatz/WeylShiftEnvelope.lean`, `BealeCollatz/ShellMeasureBridge.lean`, & `BealeCollatz/MasterBridgeClosure.lean`: Transition-shell entry floor ($q \ge 45$), lumped $3 \times 3$ greedy-motif transfer bound ($240/2401$), $2^4$ margin-guard integer certificates ($< 1/2000$), and four-slice Fejer-Weyl zero-survivor integer closure (**Theorems 80 & E3**).
* `BealeCollatz/UnconditionalClosure.lean` & `BealeCollatz/PuristAudit.lean`: Global strong-induction reduction theorems above $2^{71}$ and $2^{72}$ (**Theorems 78 & 81**) and `#print axioms` audit gate.
* `VERIFICATION.md`: Module-by-module referee audit cross-reference (`BC-001` through `BC-010`).

---

## 4. Reproducible Verification Commands

    lake build
    lake env lean BealeCollatz/PuristAudit.lean
    lake exe lean4checker --fresh BealeCollatzLemmas
    lake exe lean4checker --fresh BealeFramework_v4_1_3
    lake exe lean4checker --fresh BealeCollatz.OrbitFejerCancel

---

## 5. Citation

If referencing this formalization or its archival records, please cite:

    @misc{Beale2026_Lean4_v1,
      author       = {Beale, Andrew C.},
      alias        = {Bealey},
      title        = {The Beale-Collatz Framework (v1.0.0-unconditional-8056): Machine-Checked Lean 4 Formalization and Cryptographic Verification Ledger},
      year         = {2026},
      version      = {v1.0.0-unconditional-8056},
      note         = {Concept DOI: 10.5281/zenodo.25213358; Commit fc09a1a}
    }

---

## 6. Authorship & AI Assistance Disclosure

The **Beale-Collatz Framework**, along with all mathematical definitions, conjectures, theorems, proofs, Lean 4 formalizations, and computational verification architectures in this repository, is the sole original work of **Andrew C. Beale (AKA Bealey)** (Verwood, Dorset, England; conceived beginning 13 February 2024; *Dedicated to Matis, Lucie, and Aja*).

During manuscript and code preparation, **Google Gemini** was utilized solely as an auxiliary technical tool for symbolic cross-checking, LaTeX typesetting, Lean 4 syntax structuring, and literature cross-referencing. Every mathematical argument, Lean proof, and computational certificate has been independently audited and verified by the author, who assumes full responsibility for the accuracy of this work.
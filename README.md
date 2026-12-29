# Beale–Collatz Lean 4 Conditional Spectral-Budget Reduction

This repository contains a machine-checked Lean 4 formalization of a **conditional spectral-budget reduction** for the Collatz conjecture (`TrustedCore.GlobalConvergenceStatement`).

## Formal Verification Status

- **Main Theorem:** `BealeCollatz.beale_global_collatz_convergence_of_fejer_weyl` (in `BealeCollatz/GlobalClosureStatement.lean`)
- **Axiom Footprint (verified via `PuristAudit.lean` & `lean4checker`):** Depends strictly on standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`, with **0 `sorryAx`**, **0 `native_decide`**, and **0 custom axioms**.
- **Scope Note:** The theorem is a **conditional reduction template**, not an assumption-free proof of the Collatz conjecture. It formally proves that `TrustedCore.GlobalConvergenceStatement` follows once the computational base floor below $2^{71}$ (`BarinaBaseFloor`), the survivor-to-descent bridge, and the uniform Fejér–Weyl spectral envelope bounds are supplied.

## Explicit Hypothesis Ledger (`GlobalClosureStatement.lean`)

| Lean Parameter | Mathematical Role |
| :--- | :--- |
| `h_barina : BarinaBaseFloor ...` | Convergence for all $1 \le n < 2^{71}$ (matching published computational verification). |
| `h_not_survives_descends` | Every odd $n \ge 2^{71}$ outside `survives` reaches some $1 \le m < n$ in $j$ Collatz steps. |
| `F : FejerSpectralDecomposition B_s survives` | Pointwise Fejér majorant and main/error decomposition on each dyadic shell $B_s \ge 72$. |
| `h_mu` | Main-term spectral bound $\le 286 / 10^{13}$ for all $B_s \ge 72$. |
| `h_err_split` | Error-term splitting $|E_{\mathrm{err}}| \le \frac{240}{2401} + \frac{1}{2000} + |E_{\mathrm{high}}|$. |
| `h_decomp`, `h_diag` | High-frequency split $E_{\mathrm{high}} = E_{\mathrm{diag}} + E_{\mathrm{cross}}$ with $|E_{\mathrm{diag}}| \le 0.840$. |
| `h_weyl`, `h_env_decay`, `hH`, `hC_*`, `h_trunc` | Uniform van der Corput / Weyl shift decay $|E_{\mathrm{cross}}| \le W_{\mathrm{env}} + |R_{\mathrm{trunc}}| \le 0.058$. |

## Reproducing Locally

```bash
lake exe cache get
lake build
lake env lean BealeCollatz/PuristAudit.lean
lake exe lean4checker --fresh BealeCollatzLemmas
```
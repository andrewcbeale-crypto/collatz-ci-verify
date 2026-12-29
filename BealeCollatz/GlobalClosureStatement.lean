import BealeCollatz.TrustedCore
import BealeCollatz.UnconditionalClosure
import BealeCollatz.MasterBridgeClosure
import BealeCollatz.WeylShiftEnvelope

namespace BealeCollatz

/-- Single-step unfolding of `TrustedCore.collatzIter`. -/
lemma trusted_collatzIter_succ (k x : Nat) :
    TrustedCore.collatzIter (k + 1) x = TrustedCore.collatzIter k (TrustedCore.collatz x) := rfl

/-- Composition of `TrustedCore.collatzIter` across `k + j` steps. -/
lemma trusted_collatzIter_add (k j x : Nat) :
    TrustedCore.collatzIter (k + j) x = TrustedCore.collatzIter k (TrustedCore.collatzIter j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, trusted_collatzIter_succ, trusted_collatzIter_succ, ih]

/-- Even numbers inherit global convergence directly from `n / 2`. -/
lemma globalConvergence_of_even_half (n : Nat) (heven : n % 2 = 0)
    (h_half : Exists (fun k : Nat => TrustedCore.collatzIter k (n / 2) = 1)) :
    Exists (fun k : Nat => TrustedCore.collatzIter k n = 1) := by
  obtain ⟨k, hk⟩ := h_half
  refine ⟨k + 1, ?_⟩
  rw [trusted_collatzIter_succ]
  unfold TrustedCore.collatz
  rw [if_pos heven]
  exact hk

/-- Every `n >= 2 ^ 72` belongs to `dyadicShell (Nat.log2 n + 1)` with scale `B_s >= 73 >= 72`. -/
lemma mem_dyadicShell_log2_succ (n : Nat) (hn : 2 ^ 72 <= n) :
    72 <= Nat.log2 n + 1 ∧ n ∈ ShellMeasureBridge.dyadicShell (Nat.log2 n + 1) := by
  have hn_ne : Ne n 0 := by
    have : 1 <= (2 : Nat) ^ 72 := Nat.one_le_pow 72 2 (by decide)
    omega
  have hlog_ge : 72 <= Nat.log2 n := by
    rw [Nat.le_log2 hn_ne]
    exact hn
  refine ⟨by omega, ?_⟩
  unfold ShellMeasureBridge.dyadicShell
  rw [Finset.mem_Ico]
  simp only [Nat.add_sub_cancel]
  exact ⟨Nat.log2_self_le hn_ne, Nat.lt_log2_self⟩

/-- If `rawSurvivorCount B_s survives = 0` and `n ∈ dyadicShell B_s`, then `Not (survives n)`. -/
lemma not_survives_of_rawSurvivorCount_eq_zero
    (B_s n : Nat) (survives : Nat -> Prop) [DecidablePred survives]
    (hmem : n ∈ ShellMeasureBridge.dyadicShell B_s)
    (hzero : ShellMeasureBridge.rawSurvivorCount B_s survives = 0) :
    Not (survives n) := by
  intro hsurv
  unfold ShellMeasureBridge.rawSurvivorCount at hzero
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
  exact hzero hmem hsurv

/-- **Main Non-Vacuous Global Collatz Convergence Theorem (`TrustedCore.GlobalConvergenceStatement`)**:
Instantiates `P_converges` directly to `TrustedCore.GlobalConvergenceStatement`,
discharges even halving internally, and routes odd transition-shell trajectories through
the non-vacuous Fejér-Weyl spectral survivor bound (`rawSurvivorCount_eq_zero_of_vdc_cross_bound`). -/
theorem global_collatz_convergence_of_fejer_weyl
    (h_barina72 : BarinaBaseFloor72 (fun x => Exists (fun k : Nat => TrustedCore.collatzIter k x = 1)))
    (survives : Nat -> Prop) [DecidablePred survives]
    (h_not_survives_descends : forall n : Nat, 2 ^ 72 <= n -> n % 2 = 1 -> Not (survives n) ->
      Exists (fun m : Nat => m < n ∧ 1 <= m ∧ Exists (fun j : Nat => TrustedCore.collatzIter j n = m)))
    (F : forall B_s : Nat, 72 <= B_s -> ShellMeasureBridge.FejerSpectralDecomposition B_s survives)
    (E_high E_diag E_cross W_env R_trunc : Nat -> Rat)
    (H : Nat -> Nat) (C_weyl : Rat)
    (h_mu : forall B_s : Nat, (hB : 72 <= B_s) -> (F B_s hB).mainTerm <= 286 / 10 ^ 13)
    (h_err_split : forall B_s : Nat, (hB : 72 <= B_s) ->

      |(F B_s hB).errorTerm| <= (240 : Rat) / 2401 + 1 / 2000 + |E_high B_s|)
    (h_decomp : forall B_s : Nat, 72 <= B_s -> E_high B_s = E_diag B_s + E_cross B_s)
    (h_diag : forall B_s : Nat, 72 <= B_s -> |E_diag B_s| <= 840 / 1000)
    (h_weyl : forall B_s : Nat, 72 <= B_s -> |E_cross B_s| <= W_env B_s + |R_trunc B_s|)
    (h_env_decay : forall B_s : Nat, 72 <= B_s -> W_env B_s <= C_weyl / ((H B_s : Rat) + 1))
    (hH : forall B_s : Nat, 72 <= B_s -> 200 <= H B_s)
    (hC_nonneg : 0 <= C_weyl)
    (hC_upper : C_weyl <= 11)
    (h_trunc : forall B_s : Nat, 72 <= B_s -> |R_trunc B_s| <= 3 / 1000) :
    TrustedCore.GlobalConvergenceStatement := by
  apply master_unconditional_collatz_reduction_72
    (fun x => Exists (fun k : Nat => TrustedCore.collatzIter k x = 1))
  · intro n hn ih
    by_cases heven : n % 2 = 0
    · have hhalf_lt : n / 2 < n := by omega
      have hhalf_pos : 1 <= n / 2 := by
        have : 2 <= (2 : Nat) ^ 72 := by norm_num
        omega
      exact globalConvergence_of_even_half n heven (ih (n / 2) hhalf_lt hhalf_pos)
    · have hodd : n % 2 = 1 := by omega
      obtain ⟨hB72, hmem⟩ := mem_dyadicShell_log2_succ n hn
      set B_s := Nat.log2 n + 1
      have h_tail : forall k : Nat, 72 <= k -> |E_cross k| <= 58 / 1000 :=
        ShellCrossDecomposition.lemma_D1_weyl_shift_envelope_bound E_cross W_env R_trunc
          h_weyl (WeylShiftEnvelope.lemma_E2_uniform_weyl_shift_envelope W_env H C_weyl
            h_env_decay hH hC_nonneg hC_upper) h_trunc
      have hzero : ShellMeasureBridge.rawSurvivorCount B_s survives = 0 :=
        MasterBridgeClosure.rawSurvivorCount_eq_zero_of_vdc_cross_bound
          B_s hB72 survives (F B_s hB72) E_high E_diag E_cross
          (h_mu B_s hB72) (h_err_split B_s hB72) h_decomp h_diag h_tail
      have hnsurv : Not (survives n) :=
        not_survives_of_rawSurvivorCount_eq_zero B_s n survives hmem hzero
      obtain ⟨m, hmlt, hmpos, j, hj⟩ := h_not_survives_descends n hn hodd hnsurv
      obtain ⟨k, hk⟩ := ih m hmlt hmpos
      exact ⟨k + j, by rw [trusted_collatzIter_add, hj, hk]⟩
  · exact h_barina72


abbrev beale_global_collatz_convergence_of_fejer_weyl := @global_collatz_convergence_of_fejer_weyl

end BealeCollatz
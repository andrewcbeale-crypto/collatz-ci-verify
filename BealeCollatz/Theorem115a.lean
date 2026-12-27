import BealeCollatz.ValuationInvariance
import BealeCollatz.Step38Defs

namespace BealeCollatz
open _root_.BealeCollatz.Step38

theorem theorem_115a_cumNu2_congr_two_pow (n₀ r S : ℕ) (hr : Odd r)
    (h_cong : n₀ % 2 ^ (1 + cumNu2 r S) = r % 2 ^ (1 + cumNu2 r S)) :
    cumNu2 n₀ S = cumNu2 r S ∧
    BealeCollatz.TrustedCore.syracuseIter S n₀ % 2 =
      BealeCollatz.TrustedCore.syracuseIter S r % 2 := by
  suffices h_gen : ∀ A : ℕ, 1 ≤ A →
      n₀ % 2 ^ (A + cumNu2 r S) = r % 2 ^ (A + cumNu2 r S) →
      cumNu2 n₀ S = cumNu2 r S ∧
      BealeCollatz.TrustedCore.syracuseIter S n₀ % 2 ^ A =
        BealeCollatz.TrustedCore.syracuseIter S r % 2 ^ A by
  exact ⟨by simp only [cumNu2]; rw [h_nu_S, hv_step], by rw [← h_iter_n, ← h_iter_r]; simp only [_root_.BealeCollatz.TrustedCore.syracuseIter, Function.iterate_succ_apply'] at h_syr_step ⊢; exact h_syr_step⟩
  intro A hA h_c
  induction S generalizing A with
  | zero =>
    simp only [cumNu2, add_zero] at h_c ⊢
  exact ⟨by simp only [cumNu2]; rw [h_nu_S, hv_step], by rw [← h_iter_n, ← h_iter_r]; simp only [_root_.BealeCollatz.TrustedCore.syracuseIter, Function.iterate_succ_apply'] at h_syr_step ⊢; exact h_syr_step⟩
  | succ S ih =>
    set v := BealeCollatz.TrustedCore.nu2 (3 * BealeCollatz.TrustedCore.syracuseIter S r + 1)
    have h_exp : A + cumNu2 r (S + 1) = (A + v) + cumNu2 r S := by
      simp only [cumNu2]; omega
    rw [h_exp] at h_c
    obtain ⟨h_nu_S, h_iter_S⟩ := ih (Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (by omega)) h_c) (A + v) (by omega) h_c
    have hr_S_odd : Odd (BealeCollatz.TrustedCore.syracuseIter S r) :=
      (theorem_108a_syracuse_deterministic_affine_trace r S hr).1
    obtain ⟨hv_step, h_syr_step⟩ :=
      syracuseOdd_congr_two_pow
        (BealeCollatz.TrustedCore.syracuseIter S n₀)
        (BealeCollatz.TrustedCore.syracuseIter S r) A hr_S_odd hA h_iter_S
    have h_iter_n : BealeCollatz.TrustedCore.syracuseIter (S + 1) n₀ = BealeCollatz.TrustedCore.syracuseIter S (BealeCollatz.TrustedCore.syracuseOdd n₀) := by rw [BealeCollatz.TrustedCore.syracuseIter]
    have h_iter_r : BealeCollatz.TrustedCore.syracuseIter (S + 1) r = BealeCollatz.TrustedCore.syracuseIter S (BealeCollatz.TrustedCore.syracuseOdd r) := by rw [BealeCollatz.TrustedCore.syracuseIter]
  exact ⟨by simp only [cumNu2]; rw [h_nu_S, hv_step], by rw [← h_iter_n, ← h_iter_r]; simp only [_root_.BealeCollatz.TrustedCore.syracuseIter, Function.iterate_succ_apply'] at h_syr_step ⊢; exact h_syr_step⟩




end BealeCollatz

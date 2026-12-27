import BealeCollatz.Step38Defs
import BealeCollatz.ValuationInvariance

namespace BealeCollatz

/-- **Theorem 115a (`theorem_115a_cumNu2_congr_two_pow`)**:
    Two odd integers agreeing modulo `2 ^ (1 + cumNu2 r S)` undergo identical
    cumulative 2-adic valuation drops over `S` Syracuse steps and remain
    congruent modulo `2 ^ A` whenever `n₀ ≡ r [MOD 2 ^ (A + cumNu2 r S)]`. -/
theorem theorem_115a_cumNu2_congr_two_pow
    (n₀ r S : ℕ) (hr : Odd r)
    (h_cong : n₀ % 2 ^ (1 + cumNu2 r S) = r % 2 ^ (1 + cumNu2 r S)) :
    cumNu2 n₀ S = cumNu2 r S ∧
      ∀ A : ℕ, 1 ≤ A → n₀ % 2 ^ (A + cumNu2 r S) = r % 2 ^ (A + cumNu2 r S) →
        TrustedCore.syracuseIter S n₀ % 2 ^ A = TrustedCore.syracuseIter S r % 2 ^ A := by
  have h_gen : ∀ A : ℕ, 1 ≤ A → n₀ % 2 ^ (A + cumNu2 r S) = r % 2 ^ (A + cumNu2 r S) →
      cumNu2 n₀ S = cumNu2 r S ∧
        TrustedCore.syracuseIter S n₀ % 2 ^ A = TrustedCore.syracuseIter S r % 2 ^ A := by
    induction S generalizing n₀ r with
    | zero =>
      intro A _ h_c
      simp only [cumNu2, add_zero] at h_c
      exact And.intro (by simp only [cumNu2]) (by simp only [TrustedCore.syracuseIter, Function.iterate_zero, id_eq]; exact h_c)
    | succ S ih =>
      intro A hA h_c
      set v := TrustedCore.nu2 (3 * r + 1)
      have hv_pos : 1 ≤ v := TrustedCore.nu2_pos_of_odd r hr
      have h_nu_succ : cumNu2 r (S + 1) = v + cumNu2 r S := by unfold cumNu2; rfl
      have h_c1 : n₀ % 2 ^ (1 + v) = r % 2 ^ (1 + v) := by
        apply mod_two_pow_of_le (k := A + cumNu2 r (S + 1)) h_c
        omega
      have hv_step : TrustedCore.nu2 (3 * n₀ + 1) = v :=
        nu2_three_mul_add_one_congr n₀ r hr h_c1
      have h_syr_congr : TrustedCore.syracuseOdd n₀ % 2 ^ (A + cumNu2 r S) =
          TrustedCore.syracuseOdd r % 2 ^ (A + cumNu2 r S) := by
        apply syracuseOdd_congr_two_pow n₀ r (A + cumNu2 r S) hr
        have h_eq_exp : A + cumNu2 r S + v = A + cumNu2 r (S + 1) := by omega
        rw [h_eq_exp]
        exact h_c
      have hr_step : Odd (TrustedCore.syracuseOdd r) := TrustedCore.odd_syracuseOdd r hr
      obtain ⟨h_nu_S, h_syr_step⟩ := ih (TrustedCore.syracuseOdd n₀) (TrustedCore.syracuseOdd r) hr_step (A + 1) (by omega) (by
        apply mod_two_pow_of_le (k := A + cumNu2 r S) h_syr_congr
        omega)
      have h_iter_n : TrustedCore.syracuseIter (S + 1) n₀ = TrustedCore.syracuseIter S (TrustedCore.syracuseOdd n₀) := by
        simp only [TrustedCore.syracuseIter, Function.iterate_succ_apply]
      have h_iter_r : TrustedCore.syracuseIter (S + 1) r = TrustedCore.syracuseIter S (TrustedCore.syracuseOdd r) := by
        simp only [TrustedCore.syracuseIter, Function.iterate_succ_apply]
      have h_syr_A : TrustedCore.syracuseIter S (TrustedCore.syracuseOdd n₀) % 2 ^ A =
          TrustedCore.syracuseIter S (TrustedCore.syracuseOdd r) % 2 ^ A :=
        mod_two_pow_of_le h_syr_step (by omega)
      exact And.intro
        (by unfold cumNu2; rw [h_nu_S, hv_step])
        (by rw [h_iter_n, h_iter_r]; exact h_syr_A)
  exact And.intro (h_gen 1 (le_refl 1) (by simpa only [add_comm] using h_cong)).1 (fun A hA h_c => (h_gen A hA h_c).2)

end BealeCollatz
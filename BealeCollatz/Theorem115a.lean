import BealeCollatz.Step38Defs
import BealeCollatz.ValuationInvariance

namespace BealeCollatz

lemma syracuseIter_succ_comm (S x : ℕ) :
    TrustedCore.syracuseIter (S + 1) x = TrustedCore.syracuseOdd (TrustedCore.syracuseIter S x) := by
  change TrustedCore.syracuseOdd^[S + 1] x = TrustedCore.syracuseOdd (TrustedCore.syracuseOdd^[S] x)
  exact Function.iterate_succ_apply' TrustedCore.syracuseOdd S x

lemma odd_syracuseIter (S x : ℕ) (hx : Odd x) : Odd (TrustedCore.syracuseIter S x) := by
  induction S with
  | zero => simpa [TrustedCore.syracuseIter] using hx
  | succ S ih =>
    rw [syracuseIter_succ_comm]
    exact (syracuseOdd_spec _ ih).1

lemma mod_two_pow_le {a b k m : ℕ} (hkm : k ≤ m) (h : a % 2 ^ m = b % 2 ^ m) :
    a % 2 ^ k = b % 2 ^ k := by
  have hdvd : 2 ^ k ∣ 2 ^ m := Nat.pow_dvd_pow 2 hkm
  rw [← Nat.mod_mod_of_dvd a hdvd, h, Nat.mod_mod_of_dvd b hdvd]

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
    induction S with
    | zero =>
      intro A _ h_c
      simp only [cumNu2, add_zero] at h_c
      exact And.intro rfl (by simpa [TrustedCore.syracuseIter] using h_c)
    | succ S ih =>
      intro A hA h_c
      set vS := TrustedCore.nu2 (3 * TrustedCore.syracuseIter S r + 1)
      have h_nu_succ : cumNu2 r (S + 1) = cumNu2 r S + vS := rfl
      have h_cong_S : n₀ % 2 ^ (1 + cumNu2 r S) = r % 2 ^ (1 + cumNu2 r S) :=
        mod_two_pow_le (by omega) h_cong
      have h_exp : A + cumNu2 r (S + 1) = (A + vS) + cumNu2 r S := by omega
      rw [h_exp] at h_c
      obtain ⟨h_nu_S, h_iter_congr⟩ := ih h_cong_S (A + vS) (by omega) h_c
      have h_odd_S : Odd (TrustedCore.syracuseIter S r) := odd_syracuseIter S r hr
      obtain ⟨hv_step, h_syr_step⟩ :=
        syracuseOdd_congr_two_pow (TrustedCore.syracuseIter S n₀) (TrustedCore.syracuseIter S r) A h_odd_S hA h_iter_congr
      exact And.intro
        (by change cumNu2 n₀ S + TrustedCore.nu2 (3 * TrustedCore.syracuseIter S n₀ + 1) = cumNu2 r S + vS; rw [h_nu_S, hv_step])
        (by rw [syracuseIter_succ_comm S n₀, syracuseIter_succ_comm S r]; exact h_syr_step)
  exact And.intro (h_gen 1 (le_refl 1) (by simpa only [add_comm] using h_cong)).1 (fun A hA h_c => (h_gen A hA h_c).2)

end BealeCollatz
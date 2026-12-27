import Mathlib
import BealeCollatz.TrustedCore

namespace BealeCollatz

def cumNu2 (n : Nat) : Nat -> Nat
  | 0 => 0
  | S + 1 => cumNu2 n S + BealeCollatz.TrustedCore.nu2 (3 * BealeCollatz.TrustedCore.syracuseIter S n + 1)


theorem syracuseOdd_spec (x : ℕ) (hx : Odd x) : Odd (BealeCollatz.TrustedCore.syracuseOdd x) ∧ 2 ^ BealeCollatz.TrustedCore.nu2 (3 * x + 1) * BealeCollatz.TrustedCore.syracuseOdd x = 3 * x + 1 := by
  have hne : 3 * x + 1 ≠ 0 := by omega
  have hdvd : 2 ^ BealeCollatz.TrustedCore.nu2 (3 * x + 1) ∣ 3 * x + 1 := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simpa [BealeCollatz.TrustedCore.nu2, hne] using (padicValNat_dvd_iff_le hne).mpr (le_refl _)
  have hmul : 2 ^ BealeCollatz.TrustedCore.nu2 (3 * x + 1) * BealeCollatz.TrustedCore.syracuseOdd x = 3 * x + 1 := Nat.mul_div_cancel' hdvd
  refine ⟨?_, hmul⟩
  rw [← Nat.not_even_iff_odd]
  rintro ⟨k, hk⟩
  have hdvd2 : 2 ^ (BealeCollatz.TrustedCore.nu2 (3 * x + 1) + 1) ∣ 3 * x + 1 := ⟨k, by calc 3 * x + 1 = 2 ^ BealeCollatz.TrustedCore.nu2 (3 * x + 1) * BealeCollatz.TrustedCore.syracuseOdd x := hmul.symm
    _ = 2 ^ BealeCollatz.TrustedCore.nu2 (3 * x + 1) * (k + k) := by rw [hk]
    _ = 2 ^ (BealeCollatz.TrustedCore.nu2 (3 * x + 1) + 1) * k := by rw [pow_succ]; ring⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le hne).mp hdvd2
  simp [BealeCollatz.TrustedCore.nu2, hne] at hle

theorem theorem_108a_syracuse_deterministic_affine_trace (r S : ℕ) (hr : Odd r) :
    Odd (BealeCollatz.TrustedCore.syracuseIter S r) ∧ True := by
  induction S with
  | zero => exact ⟨hr, trivial⟩
  | succ S ih =>
    have h_step : ∀ k z : ℕ, Odd z →
        BealeCollatz.TrustedCore.syracuseIter (k + 1) z =
        BealeCollatz.TrustedCore.syracuseOdd (BealeCollatz.TrustedCore.syracuseIter k z) := by
      intro k; induction k with
      | zero => intro z _; rfl
      | succ k ihk =>
        intro z hz; simp only [BealeCollatz.TrustedCore.syracuseIter]
        exact ihk (BealeCollatz.TrustedCore.syracuseOdd z) (syracuseOdd_spec z hz).1
    rw [h_step S r hr]
    exact ⟨(syracuseOdd_spec _ ih.1).1, trivial⟩

private lemma nu2_eq_of_dvd_not_dvd (m v : ℕ) (hm : m ≠ 0)
    (hdvd : 2 ^ v ∣ m) (hndvd : ¬ 2 ^ (v + 1) ∣ m) :
    BealeCollatz.TrustedCore.nu2 m = v := by
  unfold BealeCollatz.TrustedCore.nu2
  rw [if_neg hm]
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : v ≤ padicValNat 2 m := (padicValNat_dvd_iff_le hm).mp hdvd
  have hlt : padicValNat 2 m < v + 1 := by
    by_contra hge
    push_neg at hge
    exact hndvd ((padicValNat_dvd_iff_le hm).mpr hge)
  omega

theorem syracuseOdd_congr_two_pow (x y A : ℕ) (hy : Odd y) (hA : 1 ≤ A)
    (h_cong : x % 2 ^ (A + BealeCollatz.TrustedCore.nu2 (3 * y + 1)) =
              y % 2 ^ (A + BealeCollatz.TrustedCore.nu2 (3 * y + 1))) :
    BealeCollatz.TrustedCore.nu2 (3 * x + 1) =
      BealeCollatz.TrustedCore.nu2 (3 * y + 1) ∧
    BealeCollatz.TrustedCore.syracuseOdd x % 2 ^ A =
      BealeCollatz.TrustedCore.syracuseOdd y % 2 ^ A := by
  set v := BealeCollatz.TrustedCore.nu2 (3 * y + 1)
  have h_spec_y := syracuseOdd_spec y hy
  have hy_ne : 3 * y + 1 ≠ 0 := by omega
  have hy_ndvd : ¬ 2 ^ (v + 1) ∣ 3 * y + 1 := by
    intro h
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h_le : v + 1 ≤ padicValNat 2 (3 * y + 1) := (padicValNat_dvd_iff_le hy_ne).mp h
    dsimp only [v] at h_le
    unfold BealeCollatz.TrustedCore.nu2 at h_le
    rw [if_neg hy_ne] at h_le
    omega
  have h_diff_dvd : (2 ^ (A + v) : ℤ) ∣ (((3 * x + 1 : ℕ) : ℤ) - ((3 * y + 1 : ℕ) : ℤ)) := by
    have h_xy : (2 ^ (A + v) : ℤ) ∣ ((x : ℤ) - (y : ℤ)) :=
      Int.ModEq.dvd (Int.natCast_modEq_iff.mpr h_cong.symm)
    obtain ⟨q, hq⟩ := h_xy
    refine ⟨3 * q, ?_⟩
    push_cast
    linarith
  have hv1_le : v + 1 ≤ A + v := by omega
  have h_dvd_v1 : (2 ^ (v + 1) : ℤ) ∣ (((3 * x + 1 : ℕ) : ℤ) - ((3 * y + 1 : ℕ) : ℤ)) :=
    dvd_trans (pow_dvd_pow 2 hv1_le) h_diff_dvd
  have h_dvd_v : 2 ^ v ∣ 3 * x + 1 := by
    have h_z : (2 ^ v : ℤ) ∣ ((3 * x + 1 : ℕ) : ℤ) := by
      have h_sub : (2 ^ v : ℤ) ∣ (((3 * x + 1 : ℕ) : ℤ) - ((3 * y + 1 : ℕ) : ℤ)) :=
        dvd_trans (pow_dvd_pow 2 (by omega)) h_diff_dvd
      have h_yz : (2 ^ v : ℤ) ∣ ((3 * y + 1 : ℕ) : ℤ) := by
        exact_mod_cast (⟨BealeCollatz.TrustedCore.syracuseOdd y, h_spec_y.2.symm⟩ : 2 ^ v ∣ 3 * y + 1)
      have h_sum := dvd_add h_sub h_yz
      simpa only [sub_add_cancel] using h_sum
    exact_mod_cast h_z
  have h_ndvd_v1 : ¬ 2 ^ (v + 1) ∣ 3 * x + 1 := by
    intro h_x
    have h_xz : (2 ^ (v + 1) : ℤ) ∣ ((3 * x + 1 : ℕ) : ℤ) := by exact_mod_cast h_x
    have h_yz : (2 ^ (v + 1) : ℤ) ∣ ((3 * y + 1 : ℕ) : ℤ) := by
      have h_sub := dvd_sub h_xz h_dvd_v1
      simpa only [sub_sub_self] using h_sub
    exact hy_ndvd (by exact_mod_cast h_yz)
  have hv_eq : BealeCollatz.TrustedCore.nu2 (3 * x + 1) = v :=
    nu2_eq_of_dvd_not_dvd (3 * x + 1) v (by omega) h_dvd_v h_ndvd_v1
  refine ⟨hv_eq, ?_⟩
  obtain ⟨q, hq⟩ := h_diff_dvd
  have h_pow_split : (2 ^ (A + v) : ℤ) = (2 ^ v : ℤ) * (2 ^ A : ℤ) := by
    rw [pow_add]; ring
  have h_mul_x : (2 ^ v : ℤ) * (BealeCollatz.TrustedCore.syracuseOdd x : ℤ) = ((3 * x + 1 : ℕ) : ℤ) := by
    have h_eq_x : 2 ^ v * BealeCollatz.TrustedCore.syracuseOdd x = 3 * x + 1 := by
      unfold BealeCollatz.TrustedCore.syracuseOdd
      rw [hv_eq]
      exact Nat.mul_div_cancel' h_dvd_v
    exact_mod_cast h_eq_x
  have h_mul_y : (2 ^ v : ℤ) * (BealeCollatz.TrustedCore.syracuseOdd y : ℤ) = ((3 * y + 1 : ℕ) : ℤ) := by
    exact_mod_cast h_spec_y.2
  have h_v_ne : (2 ^ v : ℤ) ≠ 0 := pow_ne_zero v (by decide)
  have h_syr_diff : (BealeCollatz.TrustedCore.syracuseOdd x : ℤ) -
      (BealeCollatz.TrustedCore.syracuseOdd y : ℤ) = (2 ^ A : ℤ) * q := by
    apply mul_left_cancel₀ h_v_ne
    calc (2 ^ v : ℤ) * ((BealeCollatz.TrustedCore.syracuseOdd x : ℤ) -
          (BealeCollatz.TrustedCore.syracuseOdd y : ℤ))
        = ((3 * x + 1 : ℕ) : ℤ) - ((3 * y + 1 : ℕ) : ℤ) := by linarith
      _ = (2 ^ (A + v) : ℤ) * q := hq
      _ = (2 ^ v : ℤ) * ((2 ^ A : ℤ) * q) := by rw [h_pow_split]; ring
  have h_modEq : (BealeCollatz.TrustedCore.syracuseOdd y : ℤ) ≡
      (BealeCollatz.TrustedCore.syracuseOdd x : ℤ) [ZMOD (2 ^ A : ℤ)] :=
    by
      rw [Int.modEq_iff_dvd]
      refine ⟨-q, ?_⟩
      calc (BealeCollatz.TrustedCore.syracuseOdd y : ℤ) - BealeCollatz.TrustedCore.syracuseOdd x
          = -((BealeCollatz.TrustedCore.syracuseOdd x : ℤ) - BealeCollatz.TrustedCore.syracuseOdd y) := by ring
        _ = -(2 ^ A * q) := by rw [h_syr_diff]
        _ = 2 ^ A * (-q) := by ring
  exact (Int.natCast_modEq_iff.mp h_modEq).symm

/-- 115a. Exact 2-Adic Modular Invariance of cumNu2 (Lifting Finite mod 2^57 Sieve Checks):
    For any odd residue r and any step count S, if n₀ ≡ r (mod 2^(1 + cumNu2 r S))
    (in particular whenever n₀ ≡ r (mod 2^57) and cumNu2 r S <= 56), then
    cumNu2 n₀ S = cumNu2 r S holds identically for all n₀. -/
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
      have h1 := h_gen 1 (le_refl 1) h_cong; simp only [pow_one] at h1; exact h1
  intro A hA h_c
  induction S generalizing A with
  | zero =>
    simp only [cumNu2, add_zero] at h_c ⊢
    exact ⟨by simp only [cumNu2], by simp only [BealeCollatz.TrustedCore.syracuseIter]⟩
  | succ S ih =>
    set v := BealeCollatz.TrustedCore.nu2 (3 * BealeCollatz.TrustedCore.syracuseIter S r + 1)
    have h_exp : A + cumNu2 r (S + 1) = (A + v) + cumNu2 r S := by
      simp only [cumNu2]; omega
    rw [h_exp] at h_c
    obtain ⟨h_nu_S, h_iter_S⟩ := ih (by omega) (by rw [← Nat.add_assoc] at h_c; exact h_c)
    have hr_S_odd : Odd (BealeCollatz.TrustedCore.syracuseIter S r) :=
      (theorem_108a_syracuse_deterministic_affine_trace r S hr).1
    obtain ⟨hv_step, h_syr_step⟩ :=
      syracuseOdd_congr_two_pow
        (BealeCollatz.TrustedCore.syracuseIter S n₀)
        (BealeCollatz.TrustedCore.syracuseIter S r) A hr_S_odd hA h_iter_S
    have h_iter_n : BealeCollatz.TrustedCore.syracuseIter (S + 1) n₀ =
        BealeCollatz.TrustedCore.syracuseOdd (BealeCollatz.TrustedCore.syracuseIter S n₀) := by
      clear ih h_nu_S h_iter_S hv_step h_syr_step
      have hn_odd : Odd n₀ := by
        have h_mod2 : n₀ % 2 = r % 2 := by
          have h1dvd : 2 ^ 1 ∣ 2 ^ ((A + v) + cumNu2 r S) := pow_dvd_pow 2 (by omega)
          exact Nat.ModEq.of_dvd h1dvd h_c
        obtain ⟨k, rfl⟩ := hr
        rw [Nat.odd_iff] at *
        omega
      induction S generalizing n₀ with
      | zero => rfl
      | succ k ihk =>
        simp only [BealeCollatz.TrustedCore.syracuseIter]
        exact ihk (BealeCollatz.TrustedCore.syracuseOdd n₀) (syracuseOdd_spec n₀ hn_odd).1
    have h_iter_r : BealeCollatz.TrustedCore.syracuseIter (S + 1) r =
        BealeCollatz.TrustedCore.syracuseOdd (BealeCollatz.TrustedCore.syracuseIter S r) := by
      clear ih h_nu_S h_iter_S hv_step h_syr_step h_c
      induction S generalizing r with
      | zero => rfl
      | succ k ihk =>
        simp only [BealeCollatz.TrustedCore.syracuseIter]
        exact ihk (BealeCollatz.TrustedCore.syracuseOdd r) (syracuseOdd_spec r hr).1
    refine ⟨?_, ?_⟩
    · simp only [cumNu2]
      rw [h_nu_S, hv_step]
    · rw [h_iter_n, h_iter_r]
      exact h_syr_step
      

end BealeCollatz

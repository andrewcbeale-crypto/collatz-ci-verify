import Mathlib
import BealeCollatz.TrustedCore
import BealeCollatz.Step38Defs
import BealeCollatz.ValuationInvariance

namespace BealeCollatz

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
    exact ⟨by simp, h_c⟩
  | succ S ih =>
    set v := BealeCollatz.TrustedCore.nu2 (3 * BealeCollatz.TrustedCore.syracuseIter S r + 1)
    have h_exp : A + cumNu2 r (S + 1) = (A + v) + cumNu2 r S := by
      dsimp only [BealeCollatz.TrustedCore.cumNu2]; omega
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
    refine ⟨?_, ?_⟩
  · rw [h_nu_S, hv_step]
    · rw [h_iter_n, h_iter_r]
      exact h_syr_step


def inMod57Classes (n : Nat) : Prop :=
  let r := n % 144115188075855872
  r = 57155533502935199 \/ r = 66130386803486879 \/
  r = 90900184754024607 \/ r = 1080922335316127 \/
  r = 101286014044309663 \/ r = 100478037280393375 \/
  r = 28420443242465439 \/ r = 106670486768027807

def inMod57ClassesBool (n : Nat) : Bool :=
  let r := n % 144115188075855872
  r == 57155533502935199 || r == 66130386803486879 ||
  r == 90900184754024607 || r == 1080922335316127 ||
  r == 101286014044309663 || r == 100478037280393375 ||
  r == 28420443242465439 || r == 106670486768027807


theorem nu2Fast_odd (fuel c : Nat) (hc2 : c % 2 ≠ 0) :
    BealeCollatz.Step38.nu2Fast fuel c = 0 := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [BealeCollatz.Step38.nu2Fast]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hc2]

theorem nu2_of_odd (c : Nat) (hc : c ≠ 0) (hc2 : c % 2 ≠ 0) :
    BealeCollatz.TrustedCore.nu2 c = 0 := by
  unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hc]
  have hnd : Not (2 ^ 1 ∣ c) := by omega
  have hle : padicValNat 2 c < 1 := by
    by_contra hg; push_neg at hg; exact hnd ((padicValNat_dvd_iff_le hc).mpr hg)
  omega

theorem padicValNat_two_pow_mul (a m : Nat) (hm : m ≠ 0) : padicValNat 2 (2 ^ a * m) = a + padicValNat 2 m := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (pow_ne_zero a (by norm_num)) hm, padicValNat.prime_pow]

theorem nu2Fast_not_dvd4 (fuel c : Nat) (hc : c ≠ 0) (hc4 : c % 4 ≠ 0) :
    BealeCollatz.Step38.nu2Fast (fuel + 1) c = BealeCollatz.TrustedCore.nu2 c := by
  rw [BealeCollatz.Step38.nu2Fast]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hc4]
  split_ifs with h1
  . obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h1; have hk : k ≠ 0 := by omega
    rw [Nat.mul_div_cancel_left k (by decide), nu2Fast_odd fuel k (by omega)]
    unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hc]
    have heq : 2 * k = 2 ^ 1 * k := by norm_num
    rw [heq, padicValNat_two_pow_mul 1 k hk]; simp [hk]; try omega
  . exact (nu2_of_odd c hc h1).symm


theorem nu2Fast_not_dvd16 (fuel c : Nat) (hc : c ≠ 0) (hc16 : c % 16 ≠ 0) :
    BealeCollatz.Step38.nu2Fast (fuel + 2) c = BealeCollatz.TrustedCore.nu2 c := by
  rw [BealeCollatz.Step38.nu2Fast]
  rw [if_neg (by omega), if_neg (by omega), if_neg hc16]
  split_ifs with h2 h1
  . obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h2; have hk : k ≠ 0 := by omega
    rw [Nat.mul_div_cancel_left k (by decide), nu2Fast_not_dvd4 fuel k hk (by omega)]
    unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hc]
    have heq : 4 * k = 2 ^ 2 * k := by norm_num
    rw [heq, padicValNat_two_pow_mul 2 k hk]; simp [hk]; try omega
  . obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h1; have hk : k ≠ 0 := by omega
    rw [Nat.mul_div_cancel_left k (by decide), nu2Fast_odd (fuel + 1) k (by omega)]
    have hk_odd : k % 2 = 1 := by omega
    unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hc]
    have heq : 2 * k = 2 ^ 1 * k := by norm_num
    rw [heq, padicValNat_two_pow_mul 1 k hk]; simp [hk]; try omega
  . exact (nu2_of_odd c hc h1).symm

theorem nu2Fast_not_dvd256 (fuel c : Nat) (hc : c ≠ 0) (hc256 : c % 256 ≠ 0) :
    BealeCollatz.Step38.nu2Fast (fuel + 3) c = BealeCollatz.TrustedCore.nu2 c := by
  rw [BealeCollatz.Step38.nu2Fast]
  rw [if_neg (by omega), if_neg hc256]
  split_ifs with h4 h2 h1
  . obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h4; have hk : k ≠ 0 := by omega
    rw [Nat.mul_div_cancel_left k (by decide), nu2Fast_not_dvd16 fuel k hk (by omega)]
    unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hc]
    have heq : 16 * k = 2 ^ 4 * k := by norm_num
    rw [heq, padicValNat_two_pow_mul 4 k hk]; simp [hk]; try omega
  . obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h2; have hk : k ≠ 0 := by omega
    rw [Nat.mul_div_cancel_left k (by decide), nu2Fast_not_dvd4 (fuel + 1) k hk (by omega)]
    unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hc]
    have heq : 4 * k = 2 ^ 2 * k := by norm_num
    rw [heq, padicValNat_two_pow_mul 2 k hk]; simp [hk]; try omega
  . obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h1; have hk : k ≠ 0 := by omega
    rw [Nat.mul_div_cancel_left k (by decide), nu2Fast_odd (fuel + 2) k (by omega)]
    unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hc]
    have heq : 2 * k = 2 ^ 1 * k := by norm_num
    rw [heq, padicValNat_two_pow_mul 1 k hk]; simp [hk]; try omega
  . exact (nu2_of_odd c hc h1).symm

theorem nu2Fast_not_dvd65536 (fuel c : Nat) (hc : c ≠ 0) (hc65 : c % 65536 ≠ 0) :
    BealeCollatz.Step38.nu2Fast (fuel + 4) c = BealeCollatz.TrustedCore.nu2 c := by
  rw [BealeCollatz.Step38.nu2Fast]
  rw [if_neg hc65]
  split_ifs with h8 h4 h2 h1
  . obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h8; have hk : k ≠ 0 := by omega
    rw [Nat.mul_div_cancel_left k (by decide), nu2Fast_not_dvd256 fuel k hk (by omega)]
    unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hc]
    have heq : 256 * k = 2 ^ 8 * k := by norm_num
    rw [heq, padicValNat_two_pow_mul 8 k hk]; simp [hk]; try omega
  . obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h4; have hk : k ≠ 0 := by omega
    rw [Nat.mul_div_cancel_left k (by decide), nu2Fast_not_dvd16 (fuel + 1) k hk (by omega)]
    unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hc]
    have heq : 16 * k = 2 ^ 4 * k := by norm_num
    rw [heq, padicValNat_two_pow_mul 4 k hk]; simp [hk]; try omega
  . obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h2; have hk : k ≠ 0 := by omega
    rw [Nat.mul_div_cancel_left k (by decide), nu2Fast_not_dvd4 (fuel + 2) k hk (by omega)]
    unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hc]
    have heq : 4 * k = 2 ^ 2 * k := by norm_num
    rw [heq, padicValNat_two_pow_mul 2 k hk]; simp [hk]; try omega
  . obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h1; have hk : k ≠ 0 := by omega
    rw [Nat.mul_div_cancel_left k (by decide), nu2Fast_odd (fuel + 3) k (by omega)]
    unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hc]
    have heq : 2 * k = 2 ^ 1 * k := by norm_num
    rw [heq, padicValNat_two_pow_mul 1 k hk]; simp [hk]; try omega
  . exact (nu2_of_odd c hc h1).symm

theorem nu2Fast_eq_nu2 (fuel m : Nat) (hm : m ≠ 0) (hlt : m < 2 ^ (16 * fuel + 1)) :
    BealeCollatz.Step38.nu2Fast (fuel + 5) m = BealeCollatz.TrustedCore.nu2 m := by
  induction fuel generalizing m with
  | zero =>
    simp at hlt
    have hm1 : m = 1 := by omega
    subst hm1
    simp [BealeCollatz.Step38.nu2Fast, BealeCollatz.TrustedCore.nu2]
  | succ fuel ih =>
    have hpow_step : 2 ^ (16 * (fuel + 1) + 1) = 65536 * 2 ^ (16 * fuel + 1) := by
      have : 16 * (fuel + 1) + 1 = 16 + (16 * fuel + 1) := by omega
      rw [this, pow_add]; norm_num
    rw [BealeCollatz.Step38.nu2Fast]
    split_ifs with h16 h8 h4 h2 h1
    . obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h16; have hc : c ≠ 0 := by omega
      rw [Nat.mul_div_cancel_left c (by decide), ih c hc (by rw [hpow_step] at hlt; omega)]
      unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hm, if_neg hc]
      have h16eq : 65536 * c = 2 ^ 16 * c := by norm_num
      rw [h16eq, padicValNat_two_pow_mul 16 c hc]
    . obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h8; have hc : c ≠ 0 := by omega
      rw [Nat.mul_div_cancel_left c (by decide), nu2Fast_not_dvd65536 (fuel + 1) c hc (by omega)]
      unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hm, if_neg hc]
      have h8eq : 256 * c = 2 ^ 8 * c := by norm_num
      rw [h8eq, padicValNat_two_pow_mul 8 c hc]
    . obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h4; have hc : c ≠ 0 := by omega
      rw [Nat.mul_div_cancel_left c (by decide), nu2Fast_not_dvd65536 (fuel + 1) c hc (by omega)]
      unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hm, if_neg hc]
      have h4eq : 16 * c = 2 ^ 4 * c := by norm_num
      rw [h4eq, padicValNat_two_pow_mul 4 c hc]
    . obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h2; have hc : c ≠ 0 := by omega
      rw [Nat.mul_div_cancel_left c (by decide), nu2Fast_not_dvd65536 (fuel + 1) c hc (by omega)]
      unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hm, if_neg hc]
      have h2eq : 4 * c = 2 ^ 2 * c := by norm_num
      rw [h2eq, padicValNat_two_pow_mul 2 c hc]
    . obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h1; have hc : c ≠ 0 := by omega
      rw [Nat.mul_div_cancel_left c (by decide), nu2Fast_not_dvd65536 (fuel + 1) c hc (by omega)]
      unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hm, if_neg hc]
      have h1eq : 2 * c = 2 ^ 1 * c := by norm_num
      rw [h1eq, padicValNat_two_pow_mul 1 c hc]
    . exact (nu2_of_odd m hm h1).symm

open _root_.BealeCollatz.Step38

end BealeCollatz

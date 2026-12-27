import Mathlib
import BealeCollatz.TrustedCore
import BealeCollatz.Step38Defs
import BealeCollatz.Step38Cert0
import BealeCollatz.Step38Cert1
import BealeCollatz.Step38Cert2
import BealeCollatz.Step38Cert3
import BealeCollatz.Step38Cert4
import BealeCollatz.Step38Cert5
import BealeCollatz.Step38Cert6
import BealeCollatz.Step38Cert7
import BealeCollatz.ValuationInvariance
import BealeCollatz.CompBridge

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
      have h1 := h_gen 1 (le_refl 1) h_cong; simp only [pow_one] at h1; exact h1
  intro A hA h_c
  induction S generalizing A with
  | zero =>
    simp only [cumNu2, add_zero] at h_c ⊢
    exact ⟨by simp, h_c⟩
  | succ S ih =>
    set v := BealeCollatz.TrustedCore.nu2 (3 * BealeCollatz.TrustedCore.syracuseIter S r + 1)
    have h_exp : A + cumNu2 r (S + 1) = (A + v) + cumNu2 r S := by
      dsimp only [_root_.BealeCollatz.TrustedCore.cumNu2]; omega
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



set_option maxHeartbeats 800000 in
theorem syracuseComp_eq_bridge (r' : ℕ) (hr'_odd : Odd r') (hr'_lt : r' < 2 ^ 68) :
    ∀ S ≤ 38, syracuseIterComp S r' = BealeCollatz.TrustedCore.syracuseIter S r' ∧
      cumNu2Comp r' S = cumNu2 r' S ∧ BealeCollatz.TrustedCore.syracuseIter S r' < 2 ^ (68 + 2 * S) := by
  have h_step_odd : ∀ z : ℕ, Odd z → Odd (BealeCollatz.TrustedCore.syracuseOdd z) :=
    fun z hz => (syracuseOdd_spec z hz).1
  have h_syr_succ : ∀ k z : ℕ, Odd z →
      BealeCollatz.TrustedCore.syracuseIter (k + 1) z = BealeCollatz.TrustedCore.syracuseOdd (BealeCollatz.TrustedCore.syracuseIter k z) := by
    intro k; induction k with
    | zero => intro z _; rfl
    | succ k ihk => intro z hz; simp only [BealeCollatz.TrustedCore.syracuseIter]; exact ihk _ (h_step_odd z hz)
  have h_comp_succ : ∀ k z : ℕ, syracuseIterComp (k + 1) z = syracuseOddComp (syracuseIterComp k z) := by
    intro k; induction k with
    | zero => intro z; rfl
    | succ k ihk => intro z; simp only [syracuseIterComp]; exact ihk (syracuseOddComp z)
  intro S hS; induction S with
  | zero =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [Nat.mul_zero, Nat.add_zero]
    exact hr'_lt
  | succ S ih =>
    obtain ⟨h_it, h_cum, h_bd⟩ := ih (Nat.le_of_succ_le hS)
    have h_m_ne : 3 * BealeCollatz.TrustedCore.syracuseIter S r' + 1 ≠ 0 := Nat.succ_ne_zero _
    have h_four_bound : 3 * BealeCollatz.TrustedCore.syracuseIter S r' + 1 < 2 ^ (68 + 2 * (S + 1)) := by
      have h_pos : 1 ≤ 2 ^ (68 + 2 * S) := Nat.one_le_two_pow
      have h_step_pow : 2 ^ (68 + 2 * (S + 1)) = 4 * 2 ^ (68 + 2 * S) := by
        have h_exp : 68 + 2 * (S + 1) = (68 + 2 * S) + 2 := by omega
        rw [h_exp, pow_add]
        have h4 : (2 : ℕ) ^ 2 = 4 := rfl
        rw [h4]; ring
      rw [h_step_pow]
      calc 3 * BealeCollatz.TrustedCore.syracuseIter S r' + 1
          ≤ 3 * BealeCollatz.TrustedCore.syracuseIter S r' + 2 ^ (68 + 2 * S) := Nat.add_le_add_left h_pos _
        _ < 3 * 2 ^ (68 + 2 * S) + 2 ^ (68 + 2 * S) :=
            Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h_bd (by decide)) _
        _ = 4 * 2 ^ (68 + 2 * S) := by ring
    have h_m_lt160 : 3 * BealeCollatz.TrustedCore.syracuseIter S r' + 1 < 2 ^ (16 * 10 + 1) :=
      lt_of_lt_of_le h_four_bound (Nat.pow_le_pow_right (by decide) (by omega))
    have h_nu_eq : nu2Fast 10 (3 * syracuseIterComp S r' + 1) = BealeCollatz.TrustedCore.nu2 (3 * BealeCollatz.TrustedCore.syracuseIter S r' + 1) := by
      rw [h_it]; exact nu2Fast_eq_nu2 10 (3 * BealeCollatz.TrustedCore.syracuseIter S r' + 1) h_m_ne h_m_lt160
    have h_odd_step : syracuseOddComp (syracuseIterComp S r') = BealeCollatz.TrustedCore.syracuseOdd (BealeCollatz.TrustedCore.syracuseIter S r') := by
      unfold syracuseOddComp BealeCollatz.TrustedCore.syracuseOdd; rw [Nat.shiftRight_eq_div_pow, h_nu_eq, h_it]
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · rw [h_comp_succ, h_syr_succ S r' hr'_odd, h_odd_step]
    · simp only [cumNu2Comp, cumNu2]; rw [h_cum, h_nu_eq]
    · rw [h_syr_succ S r' hr'_odd]; unfold BealeCollatz.TrustedCore.syracuseOdd


      exact lt_of_le_of_lt (Nat.div_le_self _ _) h_four_bound
theorem verifyRange_eq_true (r k start : Nat) :
    verifyRange r k start = true -> forall i, i < k -> checkSingleLift r (start + i) = true := by
  induction k generalizing start with
  | zero => intro _ i hi; cases hi
  | succ k ih =>
    intro h i hi
    unfold verifyRange at h
    split at h
    . rename_i h_head
      cases i with
      | zero => simp only [Nat.add_zero]; exact h_head
      | succ i2 =>
        have hs := ih (start + 1) h i2 (Nat.lt_of_succ_lt_succ hi)
        have hidx : start + (i2 + 1) = (start + 1) + i2 := by omega
        rw [hidx]; exact hs
    . cases h

def verifyMod68Step38Exit : Bool :=
  ([57155533502935199, 66130386803486879, 90900184754024607,
    1080922335316127, 101286014044309663, 100478037280393375,
    28420443242465439, 106670486768027807] : List ℕ).all _root_.BealeCollatz.Step38.verifyClassStep38Exit

theorem mod_524288_of_eight_classes (rem : Nat)
    (h : rem = 57155533502935199 ∨ rem = 66130386803486879 ∨ rem = 90900184754024607 ∨
         rem = 1080922335316127 ∨ rem = 101286014044309663 ∨ rem = 100478037280393375 ∨
         rem = 28420443242465439 ∨ rem = 106670486768027807) :
    rem % 524288 = 258207 ∨ rem % 524288 = 520351 ∨ rem % 524288 = 231583 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

def inMod57EightClasses (x : Nat) : Prop :=
  x % 144115188075855872 = 57155533502935199 \/ x % 144115188075855872 = 66130386803486879 \/
  x % 144115188075855872 = 90900184754024607 \/ x % 144115188075855872 = 1080922335316127 \/
  x % 144115188075855872 = 101286014044309663 \/ x % 144115188075855872 = 100478037280393375 \/
  x % 144115188075855872 = 28420443242465439 \/ x % 144115188075855872 = 106670486768027807

private lemma eight_classes_odd :
    ∀ r ∈ ([57155533502935199, 66130386803486879, 90900184754024607,
          1080922335316127, 101286014044309663, 100478037280393375,
          28420443242465439, 106670486768027807] : List ℕ), Odd r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨28577766751467599, rfl⟩
  · exact ⟨33065193401743439, rfl⟩
  · exact ⟨45450092377012303, rfl⟩
  · exact ⟨540461167658063, rfl⟩
  · exact ⟨50643007022154831, rfl⟩
  · exact ⟨50239018640196687, rfl⟩
  · exact ⟨14210221621232719, rfl⟩
  · exact ⟨53335243384013903, rfl⟩

private lemma two_pow_57_val : (2 : ℕ) ^ 57 = 144115188075855872 := rfl

private lemma two_pow_57_even : (2 : ℕ) ^ 57 = 2 * 72057594037927936 := rfl

private lemma step38_lift_extract
    (r : ℕ) (hq_all : _root_.BealeCollatz.Step38.verifyClassStep38Exit r = true)
    (q : ℕ) (hq : q < 2048) (hr_odd : Odd (r + q * 144115188075855872))
    (hr_lt : r + q * 144115188075855872 < 2 ^ 68) :
    let r' := r + q * 144115188075855872
    (BealeCollatz.TrustedCore.syracuseIter 38 r' % 524288 ≠ 258207) ∧
    (BealeCollatz.TrustedCore.syracuseIter 38 r' % 524288 ≠ 520351) ∧
    (BealeCollatz.TrustedCore.syracuseIter 38 r' % 524288 ≠ 231583) ∧
    (19 + cumNu2 r' 38 ≤ 68) := by
  have hr'_bool := verifyRange_eq_true r 2048 0 hq_all q hq
  simp only [Nat.zero_add] at hr'_bool
  unfold _root_.BealeCollatz.Step38.checkSingleLift at hr'_bool
  dsimp only at hr'_bool
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hr'_bool
  obtain ⟨h_it, h_cum, _⟩ := syracuseComp_eq_bridge (r + q * 144115188075855872) hr_odd hr_lt 38 (le_refl 38)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h_it]; exact hr'_bool.2.1
  · rw [← h_it]; exact hr'_bool.2.2.1
  · rw [← h_it]; exact hr'_bool.2.2.2
  · rw [← h_cum]; exact hr'_bool.1

theorem theorem_138a_unconditional_step38_eight_class_exit :
    ∀ x : ℕ, inMod57EightClasses x →
      ¬ inMod57EightClasses (BealeCollatz.TrustedCore.syracuseIter 38 x) := by
  intro x hx
  have hcert : verifyMod68Step38Exit = true := by
    simp only [verifyMod68Step38Exit, List.all_cons, List.all_nil, Bool.and_true,
      _root_.BealeCollatz.Step38.cert_class_0, _root_.BealeCollatz.Step38.cert_class_1,
      _root_.BealeCollatz.Step38.cert_class_2, _root_.BealeCollatz.Step38.cert_class_3,
      _root_.BealeCollatz.Step38.cert_class_4, _root_.BealeCollatz.Step38.cert_class_5,
      _root_.BealeCollatz.Step38.cert_class_6, _root_.BealeCollatz.Step38.cert_class_7]
  have h_pow19 : (524288 : ℕ) = 2 ^ 19 := rfl
  have h_mem_r : x % 2 ^ 57 ∈ ([57155533502935199, 66130386803486879, 90900184754024607,
      1080922335316127, 101286014044309663, 100478037280393375,
      28420443242465439, 106670486768027807] : List ℕ) := by
    unfold inMod57EightClasses at hx
    rw [← two_pow_57_val] at hx
    rcases hx with h | h | h | h | h | h | h | h <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h)
  set q := (x / 2 ^ 57) % 2048
  have hq : q < 2048 := Nat.mod_lt _ (by decide)
  set r' := x % 2 ^ 57 + q * 144115188075855872
  have hx_odd : Odd x := by
    obtain ⟨m, hm⟩ := eight_classes_odd (x % 2 ^ 57) h_mem_r
    have h_div_mod := Nat.div_add_mod x (2 ^ 57)
    refine ⟨72057594037927936 * (x / 2 ^ 57) + m, ?_⟩
    calc x = 2 ^ 57 * (x / 2 ^ 57) + x % 2 ^ 57 := h_div_mod.symm
      _ = (2 * 72057594037927936) * (x / 2 ^ 57) + (2 * m + 1) := by rw [two_pow_57_even, hm]
      _ = 2 * (72057594037927936 * (x / 2 ^ 57) + m) + 1 := by ring
  have hr'_odd : Odd r' := by
    obtain ⟨m, hm⟩ := eight_classes_odd (x % 2 ^ 57) h_mem_r
    refine ⟨m + q * 72057594037927936, ?_⟩
    dsimp [r']; rw [hm]; ring
  have hx_mod68 : x % 2 ^ 68 = r' := by
    have h57_11 : 2 ^ 68 = 2 ^ 57 * 2 ^ 11 := (pow_add 2 57 11).symm
    rw [h57_11, Nat.mod_mul]
    dsimp [r', q]
    have h2048 : (2 : ℕ) ^ 11 = 2048 := rfl
    rw [h2048, two_pow_57_val]
    dsimp only [q]
    rw [two_pow_57_val]
    omega
  have hr'_lt : r' < 2 ^ 68 := by
    rw [← hx_mod68]
    exact Nat.mod_lt x (Nat.two_pow_pos 68)
  have h_iter_odd : ∀ k z : ℕ, Odd z → Odd (BealeCollatz.TrustedCore.syracuseIter k z) :=
    fun k z hz => (theorem_108a_syracuse_deterministic_affine_trace z k hz).1
  have h_syr_succ : ∀ k z : ℕ, Odd z →
      BealeCollatz.TrustedCore.syracuseIter (k + 1) z =
      BealeCollatz.TrustedCore.syracuseOdd (BealeCollatz.TrustedCore.syracuseIter k z) := by
    intro k; induction k with
    | zero => intro z _; rfl
    | succ k ihk =>
      intro z hz; simp only [BealeCollatz.TrustedCore.syracuseIter]
      exact ihk (BealeCollatz.TrustedCore.syracuseOdd z) (syracuseOdd_spec z hz).1
  unfold verifyMod68Step38Exit at hcert; rw [List.all_eq_true] at hcert
  have hq_all := hcert (x % 2 ^ 57) h_mem_r
  obtain ⟨hne1, hne2, hne3, h68_le⟩ := step38_lift_extract (x % 2 ^ 57) hq_all q hq hr'_odd hr'_lt
  clear hcert h_mem_r hq_all
  have h_congr : BealeCollatz.TrustedCore.syracuseIter 38 x % 2 ^ 19 =
      BealeCollatz.TrustedCore.syracuseIter 38 r' % 2 ^ 19 := by
    have h_in : x % 2 ^ (19 + cumNu2 r' 38) = r' % 2 ^ (19 + cumNu2 r' 38) := by
      have h_dvd : 2 ^ (19 + cumNu2 r' 38) ∣ 2 ^ 68 := Nat.pow_dvd_pow 2 h68_le
      calc x % 2 ^ (19 + cumNu2 r' 38)
          = (x % 2 ^ 68) % 2 ^ (19 + cumNu2 r' 38) := (Nat.mod_mod_of_dvd _ h_dvd).symm
        _ = r' % 2 ^ (19 + cumNu2 r' 38) := by rw [hx_mod68]
    have h_ind : ∀ S : ℕ, ∀ B : ℕ, 1 ≤ B →
        x % 2 ^ (B + cumNu2 r' S) = r' % 2 ^ (B + cumNu2 r' S) →
        BealeCollatz.TrustedCore.syracuseIter S x % 2 ^ B =
        BealeCollatz.TrustedCore.syracuseIter S r' % 2 ^ B := by
      intro S; induction S with
      | zero =>
        intro B _hB h_c0
        simp only [BealeCollatz.TrustedCore.syracuseIter, cumNu2, add_zero] at h_c0 ⊢
        exact h_c0
      | succ S ihS =>
        intro B hB h_cS
        set v := BealeCollatz.TrustedCore.nu2 (3 * BealeCollatz.TrustedCore.syracuseIter S r' + 1)
        have h_exp : B + cumNu2 r' (S + 1) = (B + v) + cumNu2 r' S := by
          simp only [cumNu2]; omega
        rw [h_exp] at h_cS
        have h_prev := ihS (B + v) (by omega) h_cS
        have hr_S_odd : Odd (BealeCollatz.TrustedCore.syracuseIter S r') := h_iter_odd S r' hr'_odd
        have h_step := (syracuseOdd_congr_two_pow
          (BealeCollatz.TrustedCore.syracuseIter S x)
          (BealeCollatz.TrustedCore.syracuseIter S r') B hr_S_odd hB h_prev).2
        rw [h_syr_succ S x hx_odd, h_syr_succ S r' hr'_odd]; exact h_step
    exact h_ind 38 19 (by omega) h_in
  intro hx38; rw [← h_pow19] at h_congr; unfold inMod57EightClasses at hx38
  have h_dvd_19_57 : 524288 ∣ 2 ^ 57 :=
    ⟨2 ^ 38, by rw [h_pow19]; exact (pow_add 2 19 38).symm⟩
  have h_mod57_19 := Nat.mod_mod_of_dvd (BealeCollatz.TrustedCore.syracuseIter 38 x) h_dvd_19_57
  rw [← h_mod57_19] at h_congr
  rw [← two_pow_57_val] at hx38
  rcases mod_524288_of_eight_classes _ hx38 with h1 | h2 | h3
  · rw [h_congr] at h1; exact absurd h1 hne1
  · rw [h_congr] at h2; exact absurd h2 hne2
  · rw [h_congr] at h3; exact absurd h3 hne3

end BealeCollatz

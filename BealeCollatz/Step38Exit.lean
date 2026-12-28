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

lemma eight_classes_odd :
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

lemma two_pow_57_val : (2 : ℕ) ^ 57 = 144115188075855872 := rfl

lemma two_pow_57_even : (2 : ℕ) ^ 57 = 2 * 72057594037927936 := rfl

/-! ### Beale 2-Adic Reflection Bridge: Step-38 Strict Descent Theorem
Computational proof by reflection in Lean 4 linking 16-bit chunked cylinder
certificates (`Step38Cert0..7`, `nu2Fast`) with structural Syracuse recursion
(`TrustedCore.syracuseIter`, `cumNu2`) via `local irreducible` opacity barriers
and exact dyadic valuation bounds (`3^38 < 2^68`). -/

lemma step38_syracuseIter_succ_comm (S x : ℕ) :
    TrustedCore.syracuseIter (S + 1) x = TrustedCore.syracuseOdd (TrustedCore.syracuseIter S x) := by
  induction S generalizing x with
  | zero => rfl
  | succ S ih => exact ih (TrustedCore.syracuseOdd x)

lemma syracuseIter_affine_le (n S : ℕ) (hn : Odd n) :
    TrustedCore.syracuseIter S n * 2 ^ cumNu2 n S ≤ 3 ^ S * n + (3 ^ S - 1) * 2 ^ cumNu2 n S := by
  induction S with
  | zero => simp [TrustedCore.syracuseIter, cumNu2]
  | succ S ih =>
    have h_step : TrustedCore.syracuseIter (S + 1) n = TrustedCore.syracuseOdd (TrustedCore.syracuseIter S n) :=
      step38_syracuseIter_succ_comm S n
    have h_nu : cumNu2 n (S + 1) = cumNu2 n S + TrustedCore.nu2 (3 * TrustedCore.syracuseIter S n + 1) := rfl
    have h_odd_S : Odd (TrustedCore.syracuseIter S n) := by
      induction S with
      | zero => simpa [TrustedCore.syracuseIter] using hn
      | succ k ihk =>
        rw [step38_syracuseIter_succ_comm]
        exact (syracuseOdd_spec (TrustedCore.syracuseIter k n) ihk).1
    have h_mul_step : TrustedCore.syracuseOdd (TrustedCore.syracuseIter S n) * 2 ^ TrustedCore.nu2 (3 * TrustedCore.syracuseIter S n + 1) = 3 * TrustedCore.syracuseIter S n + 1 := by
      rw [mul_comm]
      exact (syracuseOdd_spec _ h_odd_S).2
    have h_v_ge1 : 1 ≤ 2 ^ TrustedCore.nu2 (3 * TrustedCore.syracuseIter S n + 1) :=
      Nat.one_le_pow _ _ (by decide)
    have h3_ge1 : 1 ≤ 3 ^ S := Nat.one_le_pow _ _ (by decide)
    have h3_succ : 3 ^ (S + 1) = 3 * 3 ^ S := by ring
    calc TrustedCore.syracuseIter (S + 1) n * 2 ^ cumNu2 n (S + 1)
        = (TrustedCore.syracuseOdd (TrustedCore.syracuseIter S n) * 2 ^ TrustedCore.nu2 (3 * TrustedCore.syracuseIter S n + 1)) * 2 ^ cumNu2 n S := by rw [h_step, h_nu, pow_add]; ring
      _ = (3 * TrustedCore.syracuseIter S n + 1) * 2 ^ cumNu2 n S := by rw [h_mul_step]
      _ = 3 * (TrustedCore.syracuseIter S n * 2 ^ cumNu2 n S) + 2 ^ cumNu2 n S := by ring
      _ ≤ 3 * (3 ^ S * n + (3 ^ S - 1) * 2 ^ cumNu2 n S) + 2 ^ cumNu2 n S := by omega
      _ = (3 * 3 ^ S) * n + (3 * (3 ^ S - 1) + 1) * 2 ^ cumNu2 n S := by ring
      _ ≤ 3 ^ (S + 1) * n + (3 ^ (S + 1) - 1) * 2 ^ cumNu2 n (S + 1) := by
        have h_coef : 3 * (3 ^ S - 1) + 1 ≤ 3 * 3 ^ S - 1 := by omega
        have h_pow :
            2 ^ cumNu2 n S ≤
              2 ^ (cumNu2 n S + TrustedCore.nu2 (3 * TrustedCore.syracuseIter S n + 1)) :=
          Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
        calc
          3 * 3 ^ S * n + (3 * (3 ^ S - 1) + 1) * 2 ^ cumNu2 n S =
              3 ^ (S + 1) * n + (3 * (3 ^ S - 1) + 1) * 2 ^ cumNu2 n S := by ring
          _ ≤ 3 ^ (S + 1) * n + (3 * 3 ^ S - 1) * 2 ^ cumNu2 n S :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ h_coef) _
          _ ≤ 3 ^ (S + 1) * n +
                (3 * 3 ^ S - 1) *
                  2 ^ (cumNu2 n S + TrustedCore.nu2 (3 * TrustedCore.syracuseIter S n + 1)) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ h_pow) _
          _ = 3 ^ (S + 1) * n + (3 ^ (S + 1) - 1) * 2 ^ cumNu2 n (S + 1) := by
              rw [h3_succ, h_nu]

theorem syracuseIter_contraction_of_step38_exit
    (n S : ℕ) (hodd : Odd n) (hn : 2 ^ 72 < n) (hS : S ≤ 38) (hV : 68 ≤ cumNu2 n S) :
    TrustedCore.syracuseIter S n < n := by
  by_contra h_ge
  push_neg at h_ge
  have h_aff := syracuseIter_affine_le n S hodd
  have h3_le : 3 ^ S ≤ 3 ^ 38 := Nat.pow_le_pow_right (by decide) hS
  have h2_ge : 2 ^ 68 ≤ 2 ^ cumNu2 n S := Nat.pow_le_pow_right (by decide) hV
  have h_mul_lhs : n * 2 ^ cumNu2 n S ≤ TrustedCore.syracuseIter S n * 2 ^ cumNu2 n S := Nat.mul_le_mul_right _ h_ge
  have h_mul_3n : 3 ^ S * n ≤ 3 ^ 38 * n := Nat.mul_le_mul_right n h3_le
  have h_mul_3c : (3 ^ S - 1) * 2 ^ cumNu2 n S ≤ (3 ^ 38 - 1) * 2 ^ cumNu2 n S := Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h3_le 1)
  have h_sub : (n - (3 ^ 38 - 1)) * 2 ^ cumNu2 n S ≤ 3 ^ 38 * n := by
    rw [Nat.sub_mul]; omega
  have h_mul_2 : (n - (3 ^ 38 - 1)) * 2 ^ 68 ≤ (n - (3 ^ 38 - 1)) * 2 ^ cumNu2 n S := Nat.mul_le_mul_left _ h2_ge
  have h3_38 : (3 : ℕ) ^ 38 = 1350851717672992089 := by norm_num
  have h2_68 : (2 : ℕ) ^ 68 = 295147905179352825856 := by norm_num
  have h2_72 : (2 : ℕ) ^ 72 = 4722366482869645213696 := by norm_num
  omega

end BealeCollatz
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

end BealeCollatz

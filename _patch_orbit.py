import pathlib, re

p = pathlib.Path("BealeCollatz/OrbitFejerCancel.lean")
t = p.read_text("utf-8-sig")

t = t.replace("namespace BealeCollatz", "set_option maxHeartbeats 800000\n\nnamespace BealeCollatz", 1)

i_start = t.index("theorem verifyRange_eq_true")
i_end = t.index("def verifyMod68Step38Exit")
new_vr = """theorem verifyRange_eq_true (r k start : Nat) :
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

"""
t = t[:i_start] + new_vr + t[i_end:]

t = t.replace("_root_.BealeCollatz.Step38.verifyRange_spec", "verifyRange_eq_true", 1)

i_last = t.rindex("rcases hx38 with")
new_end = """rcases hx38 with h | h | h | h | h | h | h | h
  all_goals
    rw [h] at h_congr
    norm_num at h_congr
    by_cases heq1 : BealeCollatz.TrustedCore.syracuseIter 38 r' % 524288 = 258207
    . exact absurd heq1 hne1
    . by_cases heq2 : BealeCollatz.TrustedCore.syracuseIter 38 r' % 524288 = 520351
      . exact absurd heq2 hne2
      . by_cases heq3 : BealeCollatz.TrustedCore.syracuseIter 38 r' % 524288 = 231583
        . exact absurd heq3 hne3
        . omega
"""
t = t[:i_last] + new_end
p.write_text(t, "utf-8")

for i in range(8):
    t = t.replace(f"import BealeCollatz.Step38Cert{i}\n", "")
t = "import BealeCollatz.Step38Defs\n" + t
cls = [57155533502935199,66130386803486879,90900184754024607,1080922335316127,101286014044309663,100478037280393375,28420443242465439,106670486768027807]
stubs = "namespace BealeCollatz.Step38\n" + "\n".join([f"axiom cert_class_{i} : verifyClassStep38Exit {cls[i]} = true" for i in range(8)]) + "\nend BealeCollatz.Step38\n"
t = t.replace("namespace BealeCollatz", stubs + "\nnamespace BealeCollatz", 1)
pathlib.Path("_local_check.lean").write_text(t, "utf-8")
print("WROTE_LOCAL_CHECK_OK")

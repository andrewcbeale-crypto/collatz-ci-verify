import BealeCollatz.Step38Defs

set_option maxRecDepth 2000000

namespace BealeCollatz.Step38

theorem cert_0_0 : verifyRange 57155533502935199 512 0 = true := by decide
theorem cert_0_1 : verifyRange 57155533502935199 512 512 = true := by decide
theorem cert_0_2 : verifyRange 57155533502935199 512 1024 = true := by decide
theorem cert_0_3 : verifyRange 57155533502935199 512 1536 = true := by decide

theorem cert_class_0 : verifyClassStep38Exit 57155533502935199 = true := by
  unfold verifyClassStep38Exit
  have h01 : verifyRange 57155533502935199 1024 0 = true :=
    verifyRange_append 57155533502935199 512 512 0 cert_0_0 cert_0_1
  have h23 : verifyRange 57155533502935199 1024 1024 = true :=
    verifyRange_append 57155533502935199 512 512 1024 cert_0_2 cert_0_3
  exact verifyRange_append 57155533502935199 1024 1024 0 h01 h23

end BealeCollatz.Step38

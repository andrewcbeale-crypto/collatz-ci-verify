import BealeCollatz.Step38Defs

set_option maxHeartbeats 0
set_option maxRecDepth 2000000

namespace BealeCollatz.Step38

theorem cert_0_0 : verifyRange 57155533502935199 256 0 = true := by decide
theorem cert_0_1 : verifyRange 57155533502935199 256 256 = true := by decide
theorem cert_0_2 : verifyRange 57155533502935199 256 512 = true := by decide
theorem cert_0_3 : verifyRange 57155533502935199 256 768 = true := by decide
theorem cert_0_4 : verifyRange 57155533502935199 256 1024 = true := by decide
theorem cert_0_5 : verifyRange 57155533502935199 256 1280 = true := by decide
theorem cert_0_6 : verifyRange 57155533502935199 256 1536 = true := by decide
theorem cert_0_7 : verifyRange 57155533502935199 256 1792 = true := by decide

theorem cert_class_0 : verifyClassStep38Exit 57155533502935199 = true := by
  unfold verifyClassStep38Exit
  have h01 : verifyRange 57155533502935199 512 0 = true := verifyRange_append 57155533502935199 256 256 0 cert_0_0 cert_0_1
  have h23 : verifyRange 57155533502935199 512 512 = true := verifyRange_append 57155533502935199 256 256 512 cert_0_2 cert_0_3
  have h45 : verifyRange 57155533502935199 512 1024 = true := verifyRange_append 57155533502935199 256 256 1024 cert_0_4 cert_0_5
  have h67 : verifyRange 57155533502935199 512 1536 = true := verifyRange_append 57155533502935199 256 256 1536 cert_0_6 cert_0_7
  have h03 : verifyRange 57155533502935199 1024 0 = true := verifyRange_append 57155533502935199 512 512 0 h01 h23
  have h47 : verifyRange 57155533502935199 1024 1024 = true := verifyRange_append 57155533502935199 512 512 1024 h45 h67
  exact verifyRange_append 57155533502935199 1024 1024 0 h03 h47

end BealeCollatz.Step38

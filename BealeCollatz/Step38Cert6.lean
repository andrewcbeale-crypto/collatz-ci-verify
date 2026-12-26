import BealeCollatz.Step38Defs

set_option maxHeartbeats 0
set_option maxRecDepth 2000000

namespace BealeCollatz.Step38

theorem cert_6_0 : verifyRange 28420443242465439 256 0 = true := by decide
theorem cert_6_1 : verifyRange 28420443242465439 256 256 = true := by decide
theorem cert_6_2 : verifyRange 28420443242465439 256 512 = true := by decide
theorem cert_6_3 : verifyRange 28420443242465439 256 768 = true := by decide
theorem cert_6_4 : verifyRange 28420443242465439 256 1024 = true := by decide
theorem cert_6_5 : verifyRange 28420443242465439 256 1280 = true := by decide
theorem cert_6_6 : verifyRange 28420443242465439 256 1536 = true := by decide
theorem cert_6_7 : verifyRange 28420443242465439 256 1792 = true := by decide

theorem cert_class_6 : verifyClassStep38Exit 28420443242465439 = true := by
  unfold verifyClassStep38Exit
  have h01 : verifyRange 28420443242465439 512 0 = true := verifyRange_append 28420443242465439 256 256 0 cert_6_0 cert_6_1
  have h23 : verifyRange 28420443242465439 512 512 = true := verifyRange_append 28420443242465439 256 256 512 cert_6_2 cert_6_3
  have h45 : verifyRange 28420443242465439 512 1024 = true := verifyRange_append 28420443242465439 256 256 1024 cert_6_4 cert_6_5
  have h67 : verifyRange 28420443242465439 512 1536 = true := verifyRange_append 28420443242465439 256 256 1536 cert_6_6 cert_6_7
  have h03 : verifyRange 28420443242465439 1024 0 = true := verifyRange_append 28420443242465439 512 512 0 h01 h23
  have h47 : verifyRange 28420443242465439 1024 1024 = true := verifyRange_append 28420443242465439 512 512 1024 h45 h67
  exact verifyRange_append 28420443242465439 1024 1024 0 h03 h47

end BealeCollatz.Step38

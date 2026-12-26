import BealeCollatz.Step38Defs

set_option maxHeartbeats 0
set_option maxRecDepth 2000000

namespace BealeCollatz.Step38

theorem cert_3_0 : verifyRange 1080922335316127 256 0 = true := by decide
theorem cert_3_1 : verifyRange 1080922335316127 256 256 = true := by decide
theorem cert_3_2 : verifyRange 1080922335316127 256 512 = true := by decide
theorem cert_3_3 : verifyRange 1080922335316127 256 768 = true := by decide
theorem cert_3_4 : verifyRange 1080922335316127 256 1024 = true := by decide
theorem cert_3_5 : verifyRange 1080922335316127 256 1280 = true := by decide
theorem cert_3_6 : verifyRange 1080922335316127 256 1536 = true := by decide
theorem cert_3_7 : verifyRange 1080922335316127 256 1792 = true := by decide

theorem cert_class_3 : verifyClassStep38Exit 1080922335316127 = true := by
  unfold verifyClassStep38Exit
  have h01 : verifyRange 1080922335316127 512 0 = true := verifyRange_append 1080922335316127 256 256 0 cert_3_0 cert_3_1
  have h23 : verifyRange 1080922335316127 512 512 = true := verifyRange_append 1080922335316127 256 256 512 cert_3_2 cert_3_3
  have h45 : verifyRange 1080922335316127 512 1024 = true := verifyRange_append 1080922335316127 256 256 1024 cert_3_4 cert_3_5
  have h67 : verifyRange 1080922335316127 512 1536 = true := verifyRange_append 1080922335316127 256 256 1536 cert_3_6 cert_3_7
  have h03 : verifyRange 1080922335316127 1024 0 = true := verifyRange_append 1080922335316127 512 512 0 h01 h23
  have h47 : verifyRange 1080922335316127 1024 1024 = true := verifyRange_append 1080922335316127 512 512 1024 h45 h67
  exact verifyRange_append 1080922335316127 1024 1024 0 h03 h47

end BealeCollatz.Step38

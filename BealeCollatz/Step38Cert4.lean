import BealeCollatz.Step38Defs

set_option maxHeartbeats 0
set_option maxRecDepth 2000000

namespace BealeCollatz.Step38

theorem cert_4_0 : verifyRange 101286014044309663 256 0 = true := by decide
theorem cert_4_1 : verifyRange 101286014044309663 256 256 = true := by decide
theorem cert_4_2 : verifyRange 101286014044309663 256 512 = true := by decide
theorem cert_4_3 : verifyRange 101286014044309663 256 768 = true := by decide
theorem cert_4_4 : verifyRange 101286014044309663 256 1024 = true := by decide
theorem cert_4_5 : verifyRange 101286014044309663 256 1280 = true := by decide
theorem cert_4_6 : verifyRange 101286014044309663 256 1536 = true := by decide
theorem cert_4_7 : verifyRange 101286014044309663 256 1792 = true := by decide

theorem cert_class_4 : verifyClassStep38Exit 101286014044309663 = true := by
  unfold verifyClassStep38Exit
  have h01 : verifyRange 101286014044309663 512 0 = true := verifyRange_append 101286014044309663 256 256 0 cert_4_0 cert_4_1
  have h23 : verifyRange 101286014044309663 512 512 = true := verifyRange_append 101286014044309663 256 256 512 cert_4_2 cert_4_3
  have h45 : verifyRange 101286014044309663 512 1024 = true := verifyRange_append 101286014044309663 256 256 1024 cert_4_4 cert_4_5
  have h67 : verifyRange 101286014044309663 512 1536 = true := verifyRange_append 101286014044309663 256 256 1536 cert_4_6 cert_4_7
  have h03 : verifyRange 101286014044309663 1024 0 = true := verifyRange_append 101286014044309663 512 512 0 h01 h23
  have h47 : verifyRange 101286014044309663 1024 1024 = true := verifyRange_append 101286014044309663 512 512 1024 h45 h67
  exact verifyRange_append 101286014044309663 1024 1024 0 h03 h47

end BealeCollatz.Step38

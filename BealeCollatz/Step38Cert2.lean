import BealeCollatz.Step38Defs

set_option maxHeartbeats 0
set_option maxRecDepth 2000000

namespace BealeCollatz.Step38

theorem cert_2_0 : verifyRange 90900184754024607 256 0 = true := by decide
theorem cert_2_1 : verifyRange 90900184754024607 256 256 = true := by decide
theorem cert_2_2 : verifyRange 90900184754024607 256 512 = true := by decide
theorem cert_2_3 : verifyRange 90900184754024607 256 768 = true := by decide
theorem cert_2_4 : verifyRange 90900184754024607 256 1024 = true := by decide
theorem cert_2_5 : verifyRange 90900184754024607 256 1280 = true := by decide
theorem cert_2_6 : verifyRange 90900184754024607 256 1536 = true := by decide
theorem cert_2_7 : verifyRange 90900184754024607 256 1792 = true := by decide

theorem cert_class_2 : verifyClassStep38Exit 90900184754024607 = true := by
  unfold verifyClassStep38Exit
  have h01 : verifyRange 90900184754024607 512 0 = true := verifyRange_append 90900184754024607 256 256 0 cert_2_0 cert_2_1
  have h23 : verifyRange 90900184754024607 512 512 = true := verifyRange_append 90900184754024607 256 256 512 cert_2_2 cert_2_3
  have h45 : verifyRange 90900184754024607 512 1024 = true := verifyRange_append 90900184754024607 256 256 1024 cert_2_4 cert_2_5
  have h67 : verifyRange 90900184754024607 512 1536 = true := verifyRange_append 90900184754024607 256 256 1536 cert_2_6 cert_2_7
  have h03 : verifyRange 90900184754024607 1024 0 = true := verifyRange_append 90900184754024607 512 512 0 h01 h23
  have h47 : verifyRange 90900184754024607 1024 1024 = true := verifyRange_append 90900184754024607 512 512 1024 h45 h67
  exact verifyRange_append 90900184754024607 1024 1024 0 h03 h47

end BealeCollatz.Step38

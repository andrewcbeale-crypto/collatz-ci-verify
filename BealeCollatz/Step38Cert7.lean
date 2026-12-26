import BealeCollatz.Step38Defs

set_option maxHeartbeats 0
set_option maxRecDepth 2000000

namespace BealeCollatz.Step38

theorem cert_7_0 : verifyRange 106670486768027807 256 0 = true := by decide
theorem cert_7_1 : verifyRange 106670486768027807 256 256 = true := by decide
theorem cert_7_2 : verifyRange 106670486768027807 256 512 = true := by decide
theorem cert_7_3 : verifyRange 106670486768027807 256 768 = true := by decide
theorem cert_7_4 : verifyRange 106670486768027807 256 1024 = true := by decide
theorem cert_7_5 : verifyRange 106670486768027807 256 1280 = true := by decide
theorem cert_7_6 : verifyRange 106670486768027807 256 1536 = true := by decide
theorem cert_7_7 : verifyRange 106670486768027807 256 1792 = true := by decide

theorem cert_class_7 : verifyClassStep38Exit 106670486768027807 = true := by
  unfold verifyClassStep38Exit
  have h01 : verifyRange 106670486768027807 512 0 = true := verifyRange_append 106670486768027807 256 256 0 cert_7_0 cert_7_1
  have h23 : verifyRange 106670486768027807 512 512 = true := verifyRange_append 106670486768027807 256 256 512 cert_7_2 cert_7_3
  have h45 : verifyRange 106670486768027807 512 1024 = true := verifyRange_append 106670486768027807 256 256 1024 cert_7_4 cert_7_5
  have h67 : verifyRange 106670486768027807 512 1536 = true := verifyRange_append 106670486768027807 256 256 1536 cert_7_6 cert_7_7
  have h03 : verifyRange 106670486768027807 1024 0 = true := verifyRange_append 106670486768027807 512 512 0 h01 h23
  have h47 : verifyRange 106670486768027807 1024 1024 = true := verifyRange_append 106670486768027807 512 512 1024 h45 h67
  exact verifyRange_append 106670486768027807 1024 1024 0 h03 h47

end BealeCollatz.Step38

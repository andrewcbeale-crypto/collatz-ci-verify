import BealeCollatz.Step38Defs

set_option maxHeartbeats 0
set_option maxRecDepth 2000000

namespace BealeCollatz.Step38

theorem cert_5_0 : verifyRange 100478037280393375 256 0 = true := by decide
theorem cert_5_1 : verifyRange 100478037280393375 256 256 = true := by decide
theorem cert_5_2 : verifyRange 100478037280393375 256 512 = true := by decide
theorem cert_5_3 : verifyRange 100478037280393375 256 768 = true := by decide
theorem cert_5_4 : verifyRange 100478037280393375 256 1024 = true := by decide
theorem cert_5_5 : verifyRange 100478037280393375 256 1280 = true := by decide
theorem cert_5_6 : verifyRange 100478037280393375 256 1536 = true := by decide
theorem cert_5_7 : verifyRange 100478037280393375 256 1792 = true := by decide

theorem cert_class_5 : verifyClassStep38Exit 100478037280393375 = true := by
  unfold verifyClassStep38Exit
  have h01 : verifyRange 100478037280393375 512 0 = true := verifyRange_append 100478037280393375 256 256 0 cert_5_0 cert_5_1
  have h23 : verifyRange 100478037280393375 512 512 = true := verifyRange_append 100478037280393375 256 256 512 cert_5_2 cert_5_3
  have h45 : verifyRange 100478037280393375 512 1024 = true := verifyRange_append 100478037280393375 256 256 1024 cert_5_4 cert_5_5
  have h67 : verifyRange 100478037280393375 512 1536 = true := verifyRange_append 100478037280393375 256 256 1536 cert_5_6 cert_5_7
  have h03 : verifyRange 100478037280393375 1024 0 = true := verifyRange_append 100478037280393375 512 512 0 h01 h23
  have h47 : verifyRange 100478037280393375 1024 1024 = true := verifyRange_append 100478037280393375 512 512 1024 h45 h67
  exact verifyRange_append 100478037280393375 1024 1024 0 h03 h47

end BealeCollatz.Step38

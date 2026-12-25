import BealeCollatz.Step38Defs

set_option maxRecDepth 2000000

namespace BealeCollatz.Step38

theorem cert_5_0 : verifyRange 100478037280393375 512 0 = true := by decide
theorem cert_5_1 : verifyRange 100478037280393375 512 512 = true := by decide
theorem cert_5_2 : verifyRange 100478037280393375 512 1024 = true := by decide
theorem cert_5_3 : verifyRange 100478037280393375 512 1536 = true := by decide

theorem cert_class_5 : verifyClassStep38Exit 100478037280393375 = true := by
  unfold verifyClassStep38Exit
  have h01 : verifyRange 100478037280393375 1024 0 = true :=
    verifyRange_append 100478037280393375 512 512 0 cert_5_0 cert_5_1
  have h23 : verifyRange 100478037280393375 1024 1024 = true :=
    verifyRange_append 100478037280393375 512 512 1024 cert_5_2 cert_5_3
  exact verifyRange_append 100478037280393375 1024 1024 0 h01 h23

end BealeCollatz.Step38

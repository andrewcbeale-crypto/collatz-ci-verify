import BealeCollatz.Step38Defs

set_option maxRecDepth 2000000

namespace BealeCollatz.Step38

theorem cert_2_0 : verifyRange 90900184754024607 512 0 = true := by decide
theorem cert_2_1 : verifyRange 90900184754024607 512 512 = true := by decide
theorem cert_2_2 : verifyRange 90900184754024607 512 1024 = true := by decide
theorem cert_2_3 : verifyRange 90900184754024607 512 1536 = true := by decide

theorem cert_class_2 : verifyClassStep38Exit 90900184754024607 = true := by
  unfold verifyClassStep38Exit
  have h01 : verifyRange 90900184754024607 1024 0 = true :=
    verifyRange_append 90900184754024607 512 512 0 cert_2_0 cert_2_1
  have h23 : verifyRange 90900184754024607 1024 1024 = true :=
    verifyRange_append 90900184754024607 512 512 1024 cert_2_2 cert_2_3
  exact verifyRange_append 90900184754024607 1024 1024 0 h01 h23

end BealeCollatz.Step38

import BealeCollatz.Step38Defs

set_option maxRecDepth 2000000

namespace BealeCollatz.Step38

theorem cert_6_0 : verifyRange 28420443242465439 512 0 = true := by decide
theorem cert_6_1 : verifyRange 28420443242465439 512 512 = true := by decide
theorem cert_6_2 : verifyRange 28420443242465439 512 1024 = true := by decide
theorem cert_6_3 : verifyRange 28420443242465439 512 1536 = true := by decide

theorem cert_class_6 : verifyClassStep38Exit 28420443242465439 = true := by
  unfold verifyClassStep38Exit
  have h01 : verifyRange 28420443242465439 1024 0 = true :=
    verifyRange_append 28420443242465439 512 512 0 cert_6_0 cert_6_1
  have h23 : verifyRange 28420443242465439 1024 1024 = true :=
    verifyRange_append 28420443242465439 512 512 1024 cert_6_2 cert_6_3
  exact verifyRange_append 28420443242465439 1024 1024 0 h01 h23

end BealeCollatz.Step38

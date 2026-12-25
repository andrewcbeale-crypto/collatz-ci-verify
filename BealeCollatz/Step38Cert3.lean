import BealeCollatz.Step38Defs

set_option maxRecDepth 2000000

namespace BealeCollatz.Step38

theorem cert_3_0 : verifyRange 1080922335316127 512 0 = true := by decide
theorem cert_3_1 : verifyRange 1080922335316127 512 512 = true := by decide
theorem cert_3_2 : verifyRange 1080922335316127 512 1024 = true := by decide
theorem cert_3_3 : verifyRange 1080922335316127 512 1536 = true := by decide

theorem cert_class_3 : verifyClassStep38Exit 1080922335316127 = true := by
  unfold verifyClassStep38Exit
  have h01 : verifyRange 1080922335316127 1024 0 = true :=
    verifyRange_append 1080922335316127 512 512 0 cert_3_0 cert_3_1
  have h23 : verifyRange 1080922335316127 1024 1024 = true :=
    verifyRange_append 1080922335316127 512 512 1024 cert_3_2 cert_3_3
  exact verifyRange_append 1080922335316127 1024 1024 0 h01 h23

end BealeCollatz.Step38

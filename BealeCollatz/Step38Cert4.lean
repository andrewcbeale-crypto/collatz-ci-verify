import BealeCollatz.Step38Defs

set_option maxRecDepth 2000000

namespace BealeCollatz.Step38

theorem cert_4_0 : verifyRange 101286014044309663 512 0 = true := by decide
theorem cert_4_1 : verifyRange 101286014044309663 512 512 = true := by decide
theorem cert_4_2 : verifyRange 101286014044309663 512 1024 = true := by decide
theorem cert_4_3 : verifyRange 101286014044309663 512 1536 = true := by decide

theorem cert_class_4 : verifyClassStep38Exit 101286014044309663 = true := by
  unfold verifyClassStep38Exit
  have h01 : verifyRange 101286014044309663 1024 0 = true :=
    verifyRange_append 101286014044309663 512 512 0 cert_4_0 cert_4_1
  have h23 : verifyRange 101286014044309663 1024 1024 = true :=
    verifyRange_append 101286014044309663 512 512 1024 cert_4_2 cert_4_3
  exact verifyRange_append 101286014044309663 1024 1024 0 h01 h23

end BealeCollatz.Step38

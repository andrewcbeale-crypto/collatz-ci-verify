import BealeCollatz.Step38Defs

namespace BealeCollatz.Step38

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem cert_class_3 : verifyClassStep38Exit 1080922335316127 = true := by decide +kernel

end BealeCollatz.Step38

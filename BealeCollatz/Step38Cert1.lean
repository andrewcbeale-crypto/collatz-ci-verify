import BealeCollatz.Step38Defs

set_option maxHeartbeats 0
set_option maxRecDepth 2000000

namespace BealeCollatz.Step38

theorem cert_1_0 : verifyRange 66130386803486879 256 0 = true := by decide
theorem cert_1_1 : verifyRange 66130386803486879 256 256 = true := by decide
theorem cert_1_2 : verifyRange 66130386803486879 256 512 = true := by decide
theorem cert_1_3 : verifyRange 66130386803486879 256 768 = true := by decide
theorem cert_1_4 : verifyRange 66130386803486879 256 1024 = true := by decide
theorem cert_1_5 : verifyRange 66130386803486879 256 1280 = true := by decide
theorem cert_1_6 : verifyRange 66130386803486879 256 1536 = true := by decide
theorem cert_1_7 : verifyRange 66130386803486879 256 1792 = true := by decide

theorem cert_class_1 : verifyClassStep38Exit 66130386803486879 = true := by
  unfold verifyClassStep38Exit
  have h01 : verifyRange 66130386803486879 512 0 = true := verifyRange_append 66130386803486879 256 256 0 cert_1_0 cert_1_1
  have h23 : verifyRange 66130386803486879 512 512 = true := verifyRange_append 66130386803486879 256 256 512 cert_1_2 cert_1_3
  have h45 : verifyRange 66130386803486879 512 1024 = true := verifyRange_append 66130386803486879 256 256 1024 cert_1_4 cert_1_5
  have h67 : verifyRange 66130386803486879 512 1536 = true := verifyRange_append 66130386803486879 256 256 1536 cert_1_6 cert_1_7
  have h03 : verifyRange 66130386803486879 1024 0 = true := verifyRange_append 66130386803486879 512 512 0 h01 h23
  have h47 : verifyRange 66130386803486879 1024 1024 = true := verifyRange_append 66130386803486879 512 512 1024 h45 h67
  exact verifyRange_append 66130386803486879 1024 1024 0 h03 h47

end BealeCollatz.Step38

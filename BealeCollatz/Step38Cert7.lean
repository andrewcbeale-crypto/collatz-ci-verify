import BealeCollatz.Step38Defs

set_option maxRecDepth 2000000

namespace BealeCollatz.Step38

theorem cert_7_0 : verifyRange 106670486768027807 512 0 = true := by decide
theorem cert_7_1 : verifyRange 106670486768027807 512 512 = true := by decide
theorem cert_7_2 : verifyRange 106670486768027807 512 1024 = true := by decide
theorem cert_7_3 : verifyRange 106670486768027807 512 1536 = true := by decide

theorem cert_class_7 : verifyClassStep38Exit 106670486768027807 = true := by
  unfold verifyClassStep38Exit
  have h01 : verifyRange 106670486768027807 1024 0 = true :=
    verifyRange_append 106670486768027807 512 512 0 cert_7_0 cert_7_1
  have h23 : verifyRange 106670486768027807 1024 1024 = true :=
    verifyRange_append 106670486768027807 512 512 1024 cert_7_2 cert_7_3
  exact verifyRange_append 106670486768027807 1024 1024 0 h01 h23

end BealeCollatz.Step38

import pathlib, subprocess

CLASSES = [57155533502935199, 66130386803486879, 90900184754024607, 1080922335316127, 101286014044309663, 100478037280393375, 28420443242465439, 106670486768027807]

def main():
    target = pathlib.Path("BealeCollatz/OrbitFejerCancel.lean")
    subprocess.run(["git", "checkout", "c2c8a76", "--", str(target)], check=True)
    t = target.read_text("utf-8-sig")
    t = t.replace("524288 | 144115188075855872", "524288 \u2223 144115188075855872")
    t = t.replace("unfold _root_.BealeCollatz.Step38.checkSingleLift at hr'_bool\n  simp only", "unfold _root_.BealeCollatz.Step38.checkSingleLift at hr'_bool\n  dsimp only at hr'_bool\n  simp only", 1)
    t = t.replace("unfold _root_.BealeCollatz.Step38.verifyClassStep38Exit at hq_all", "unfold _root_.BealeCollatz.Step38.verifyClassStep38Exit at hq_all; clear hcert", 1)
    t = t.replace("obtain \u27e8\u27e8\u27e8h68_comp, hne1\u27e9, hne2\u27e9, hne3\u27e9 := hr'_bool", "have h68_comp := hr'_bool.1; have hne1 := hr'_bool.2.1.1; have hne2 := hr'_bool.2.1.2; have hne3 := hr'_bool.2.2", 1)
    t = t.replace("obtain \u27e8h_it_eq, h_cum_eq, _\u27e9 := syracuseComp_eq_bridge r' hr'_odd hr'_lt 38 (le_refl 38)", "have hbr := syracuseComp_eq_bridge r' hr'_odd hr'_lt 38 (le_refl 38)\n  have h_it_eq := hbr.1; have h_cum_eq := hbr.2.1", 1)
    t = t.replace("have h68_le : 19 + cumNu2 r' 38 \u2264 68 := by omega", "have h68_le : 19 + cumNu2 r' 38 \u2264 68 := by change 19 + cumNu2Comp r' 38 \u2264 68 at h68_comp; rw [h_cum_eq] at h68_comp; exact h68_comp", 1)
    t = t.replace("\n  rw [h_cum_eq] at h68_comp; exact h68_comp", "", 1)
    t = t.replace("\n  rw [h_it_eq] at hne1 hne2 hne3", "", 1)
    t = t.replace("2 ^ (16 * 10)", "2 ^ (16 * 5 + 1)", 1)
    t = t.replace("exact nu2Fast_eq_nu2 10", "change BealeCollatz.Step38.nu2Fast (5 + 5) _ = _; exact nu2Fast_eq_nu2 5", 1)
    nu2 = pathlib.Path("_nu2_flat.lean").read_text("utf-8")
    i_nu1, i_nu2 = t.index("theorem nu2Fast_eq_nu2"), t.index("theorem syracuseComp_eq_bridge")
    t = t[:i_nu1] + nu2 + "\n" + t[i_nu2:]
    vr = "theorem verifyRange_eq_true (r k start : Nat) :\n    verifyRange r k start = true -> forall i, i < k -> checkSingleLift r (start + i) = true := by\n  induction k generalizing start with\n  | zero => intro _ i hi; cases hi\n  | succ k ih =>\n    intro h i hi\n    unfold verifyRange at h\n    split at h\n    . rename_i h_head\n      cases i with\n      | zero => simp only [Nat.add_zero]; exact h_head\n      | succ i2 =>\n        have hs := ih (start + 1) h i2 (Nat.lt_of_succ_lt_succ hi)\n        have hidx : start + (i2 + 1) = (start + 1) + i2 := by omega\n        rw [hidx]; exact hs\n    . cases h\n\n"
    i_vr1, i_vr2 = t.index("theorem verifyRange_eq_true"), t.index("def verifyMod68Step38Exit")
    t = t[:i_vr1] + vr + t[i_vr2:]
    t = t.replace("_root_.BealeCollatz.Step38.verifyRange_spec", "verifyRange_eq_true", 1)
    i_s1, i_s2 = t.index("have step38_verifyRange_spec :"), t.index("have hr'_bool :=")
    t = t[:i_s1] + "have step38_verifyRange_spec := verifyRange_eq_true\n  " + t[i_s2:]
    helper = "theorem mod_524288_of_eight_classes (rem : Nat)\n    (h : rem = 57155533502935199 \u2228 rem = 66130386803486879 \u2228 rem = 90900184754024607 \u2228\n         rem = 1080922335316127 \u2228 rem = 101286014044309663 \u2228 rem = 100478037280393375 \u2228\n         rem = 28420443242465439 \u2228 rem = 106670486768027807) :\n    rem % 524288 = 258207 \u2228 rem % 524288 = 520351 \u2228 rem % 524288 = 231583 := by\n  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide\n\n"
    t = t.replace("theorem theorem_138a_unconditional_step38_eight_class_exit", helper + "theorem theorem_138a_unconditional_step38_eight_class_exit", 1)
    end_body = "rcases mod_524288_of_eight_classes _ hx38 with h1 | h2 | h3\n  . rw [h_congr] at h1; exact absurd h1 hne1\n  . rw [h_congr] at h2; exact absurd h2 hne2\n  . rw [h_congr] at h3; exact absurd h3 hne3\n"
    t = t[:t.rindex("rcases hx38 with")] + end_body
    target.write_text(t, "utf-8")
    raw = [l for l in t.splitlines() if "Step38Cert" not in l]
    imps = ["import BealeCollatz.Step38Defs"] + [l for l in raw if l.startswith("import ") and "Step38Defs" not in l]
    body = [l for l in raw if not l.startswith("import ")]
    merged = "\n".join(imps + body) + "\n"
    stubs = "namespace BealeCollatz.Step38\n" + "\n".join(f"axiom cert_class_{i} : verifyClassStep38Exit {c} = true" for i, c in enumerate(CLASSES)) + "\nend BealeCollatz.Step38\n"
    pathlib.Path("_local_check.lean").write_text(merged.replace("namespace BealeCollatz", stubs + "\nnamespace BealeCollatz", 1), "utf-8")
    print("PURE_ASCII_MK_READY")

if __name__ == "__main__":
    main()
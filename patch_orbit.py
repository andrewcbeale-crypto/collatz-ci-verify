p = 'BealeCollatz/OrbitFejerCancel.lean'
lines = open(p, encoding='utf-8').readlines()
assert 'unfold Nat.Coprime' in lines[444], f"Unexpected 445: {lines[444]}"
assert 'rcases hx38' in lines[659], f"Unexpected 660: {lines[659]}"

# 1. Fix lines 609..660 (verifyMod68Step38Exit + Theorem 138a)
lines[608:660] = ['''set_option maxRecDepth 2000000 in
/-- 138a. Unconditional Two-Block Exterior Exit (Priority 1 / j = 1 / S = 38 Closure):
    Certifies via Lean 4 kernel decide on all 16,384 mod-2^68 lifts + Theorem 115a
    that \u00ac inMod57EightClasses (syracuseIter 38 x) holds unconditionally for EVERY
    x in inMod57EightClasses (0 sorryAx, 0 external hypotheses). -/
theorem theorem_138a_unconditional_step38_eight_class_exit
    (x : \u2115) (hx : inMod57EightClasses x) :
    \u00ac inMod57EightClasses (BealeCollatz.TrustedCore.syracuseIter 38 x) := by
  have hcert : verifyMod68Step38Exit = true := by decide +kernel
  have h_pow19 : (524288 : \u2115) = 2 ^ 19 := by norm_num
  have h_pow57 : (144115188075855872 : \u2115) = 2 ^ 57 := by norm_num
  have h_mem_r : x % 2 ^ 57 \u2208 ([57155533502935199, 66130386803486879, 90900184754024607,
                                1080922335316127, 101286014044309663, 100478037280393375,
                                28420443242465439, 106670486768027807] : List \u2115) := by
    unfold inMod57EightClasses at hx
    rw [h_pow57] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hx
  set q := (x / 2 ^ 57) % 2048
  have hq : q \u2208 List.range 2048 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  set r' := x % 2 ^ 57 + q * 144115188075855872
  have hx_odd : Odd x := by
    have h8_odd : \u2200 r \u2208 ([57155533502935199, 66130386803486879, 90900184754024607,
                          1080922335316127, 101286014044309663, 100478037280393375,
                          28420443242465439, 106670486768027807] : List \u2115), Odd r := by decide
    obtain \u27e8m, hm\u27e9 := h8_odd (x % 2 ^ 57) h_mem_r
    have h_div_mod := Nat.div_add_mod x (2 ^ 57)
    have h_pow_val : 2 ^ 57 = 2 * 72057594037927936 := by norm_num
    exact \u27e872057594037927936 * (x / 2 ^ 57) + m, by omega\u27e9
  have hr'_odd : Odd r' := by
    have h8_odd : \u2200 r \u2208 ([57155533502935199, 66130386803486879, 90900184754024607,
                          1080922335316127, 101286014044309663, 100478037280393375,
                          28420443242465439, 106670486768027807] : List \u2115), Odd r := by decide
    obtain \u27e8m, hm\u27e9 := h8_odd (x % 2 ^ 57) h_mem_r
    exact \u27e8m + q * 72057594037927936, by dsimp [r']; omega\u27e9
  unfold verifyMod68Step38Exit at hcert
  rw [List.all_eq_true] at hcert
  have hq_all := hcert (x % 2 ^ 57) h_mem_r
  rw [List.all_eq_true] at hq_all
  have hr'_prop := of_decide_eq_true (hq_all q hq)
  obtain \u27e8h68_le, hr'_not_mem\u27e9 := hr'_prop
  have hx_mod68 : x % 2 ^ 68 = r' := by
    have h_decomp : x % 2 ^ 68 = x % 2 ^ 57 + ((x / 2 ^ 57) % 2 ^ 11) * 2 ^ 57 := by
      have h57_11 : 2 ^ 68 = 2 ^ 57 * 2 ^ 11 := by norm_num
      have h_d1 := Nat.mod_add_div x (2 ^ 57); have h_d2 := Nat.mod_add_div (x / 2 ^ 57) (2 ^ 11); omega
    rw [h_decomp]
    dsimp [r', q]
    norm_num
  have h_congr : BealeCollatz.TrustedCore.syracuseIter 38 x % 2 ^ 19 =
      BealeCollatz.TrustedCore.syracuseIter 38 r' % 2 ^ 19 := by
    have h_in : x % 2 ^ (19 + cumNu2 r' 38) = r' % 2 ^ (19 + cumNu2 r' 38) := by
      have h_dvd : 2 ^ (19 + cumNu2 r' 38) \u2223 2 ^ 68 := Nat.pow_dvd_pow 2 h68_le
      calc x % 2 ^ (19 + cumNu2 r' 38)
          = (x % 2 ^ 68) % 2 ^ (19 + cumNu2 r' 38) := (Nat.mod_mod_of_dvd _ h_dvd).symm
        _ = r' % 2 ^ (19 + cumNu2 r' 38) := by rw [hx_mod68]
    have h_ind : \u2200 S : \u2115, \u2200 B : \u2115, 1 \u2264 B \u2192
        x % 2 ^ (B + cumNu2 r' S) = r' % 2 ^ (B + cumNu2 r' S) \u2192
        BealeCollatz.TrustedCore.syracuseIter S x % 2 ^ B =
        BealeCollatz.TrustedCore.syracuseIter S r' % 2 ^ B := by
      intro S
      induction S with
      | zero =>
        intro B _hB h_c0
        simpa [BealeCollatz.TrustedCore.syracuseIter, cumNu2] using h_c0
      | succ S ihS =>
        intro B hB h_cS
        set v := BealeCollatz.TrustedCore.nu2 (3 * BealeCollatz.TrustedCore.syracuseIter S r' + 1)
        have h_exp : B + cumNu2 r' (S + 1) = (B + v) + cumNu2 r' S := by
          simp only [cumNu2]; omega
        rw [h_exp] at h_cS
        have h_prev := ihS (B + v) (by omega) h_cS
        have hr_S_odd : Odd (BealeCollatz.TrustedCore.syracuseIter S r') :=
          (theorem_108a_syracuse_deterministic_affine_trace r' S hr'_odd).1
        have h_step := (syracuseOdd_congr_two_pow
          (BealeCollatz.TrustedCore.syracuseIter S x)
          (BealeCollatz.TrustedCore.syracuseIter S r') B hr_S_odd hB h_prev).2
        have h_it_x : BealeCollatz.TrustedCore.syracuseIter (S + 1) x =
            BealeCollatz.TrustedCore.syracuseOdd (BealeCollatz.TrustedCore.syracuseIter S x) := by
          clear ihS h_prev h_step h_cS
          induction S generalizing x with
          | zero => rfl
          | succ k ihk =>
            simp only [BealeCollatz.TrustedCore.syracuseIter]
            exact ihk (BealeCollatz.TrustedCore.syracuseOdd x) (syracuseOdd_spec x hx_odd).1
        have h_it_r : BealeCollatz.TrustedCore.syracuseIter (S + 1) r' =
            BealeCollatz.TrustedCore.syracuseOdd (BealeCollatz.TrustedCore.syracuseIter S r') := by
          clear ihS h_prev h_step h_cS
          induction S generalizing r' with
          | zero => rfl
          | succ k ihk =>
            simp only [BealeCollatz.TrustedCore.syracuseIter]
            exact ihk (BealeCollatz.TrustedCore.syracuseOdd r') (syracuseOdd_spec r' hr'_odd).1
        rw [h_it_x, h_it_r]
        exact h_step
    exact h_ind 38 19 (by omega) h_in
  intro hx38
  rw [\u2190 h_pow19] at h_congr
  unfold inMod57EightClasses at hx38
  have h_mod57_19 := Nat.mod_mod_of_dvd (BealeCollatz.TrustedCore.syracuseIter 38 x) (by norm_num : 524288 \u2223 144115188075855872)
  rw [\u2190 h_mod57_19] at h_congr
  rcases hx38 with h | h | h | h | h | h | h | h <;>
    (rw [h] at h_congr; rw [\u2190 h_congr] at hr'_not_mem; exact hr'_not_mem (by decide))
''']

# 2. Fix line 543 (index 542)
lines[542] = '    exact \u27e8rfl, trivial\u27e9\n'

# 3. Remove duplicate def cumNu2 blocks (lines 516..527)
lines[515:527] = []

# 4. Restore syracuseOdd_congr_two_pow header after line 487
lines[486:487] = [lines[486], '''
theorem syracuseOdd_congr_two_pow (x y A : \u2115) (hy : Odd y) (hA : 1 \u2264 A)
    (h_cong : x % 2 ^ (A + BealeCollatz.TrustedCore.nu2 (3 * y + 1)) =
              y % 2 ^ (A + BealeCollatz.TrustedCore.nu2 (3 * y + 1))) :
    BealeCollatz.TrustedCore.nu2 (3 * x + 1) =
      BealeCollatz.TrustedCore.nu2 (3 * y + 1) \u2227
    BealeCollatz.TrustedCore.syracuseOdd x % 2 ^ A =
      BealeCollatz.TrustedCore.syracuseOdd y % 2 ^ A := by
  set v := BealeCollatz.TrustedCore.nu2 (3 * y + 1)
  have h_spec_y := syracuseOdd_spec y hy
  have hy_ne : 3 * y + 1 \u2260 0 := by omega
  have hy_ndvd : \u00ac 2 ^ (v + 1) \u2223 3 * y + 1 := by
    intro h
    have h_le : v + 1 \u2264 v := (padicValNat_dvd_iff_le hy_ne).mp h
    omega
  have h_diff_dvd : (2 ^ (A + v) : \u2124) \u2223 ((3 * x + 1 : \u2115) - (3 * y + 1 : \u2115)) := by
    have h_xy : (2 ^ (A + v) : \u2124) \u2223 ((x : \u2124) - (y : \u2124)) :=
      Int.ModEq.dvd (Int.natCast_modEq_iff.mpr h_cong.symm)
    obtain \u27e8q, hq\u27e9 := h_xy
    refine \u27e83 * q, ?_\u27e9
    push_cast
    linarith
  have hv1_le : v + 1 \u2264 A + v := by omega
  have h_dvd_v1 : (2 ^ (v + 1) : \u2124) \u2223 ((3 * x + 1 : \u2115) - (3 * y + 1 : \u2115)) :=
    dvd_trans (pow_dvd_pow 2 hv1_le) h_diff_dvd
  have h_dvd_v : 2 ^ v \u2223 3 * x + 1 := by
    have h_z : (2 ^ v : \u2124) \u2223 (3 * x + 1 : \u2115) := by
      have h_sub : (2 ^ v : \u2124) \u2223 ((3 * x + 1 : \u2115) - (3 * y + 1 : \u2115)) :=
        dvd_trans (pow_dvd_pow 2 (by omega)) h_diff_dvd
      have h_yz : (2 ^ v : \u2124) \u2223 (3 * y + 1 : \u2115) := Int.natCast_dvd_natCast.mpr
        (by unfold BealeCollatz.TrustedCore.nu2 at v; exact pow_padicValNat_dvd)
      have h_sum := dvd_add h_sub h_yz
      simpa using h_sum
    exact Int.natCast_dvd_natCast.mp h_z
  have h_ndvd_v1 : \u00ac 2 ^ (v + 1) \u2223 3 * x + 1 := by
    intro h_x
    have h_xz : (2 ^ (v + 1) : \u2124) \u2223 (3 * x + 1 : \u2115) := Int.natCast_dvd_natCast.mpr h_x
    have h_yz : (2 ^ (v + 1) : \u2124) \u2223 (3 * y + 1 : \u2115) := by
      have h_sub := dvd_sub h_xz h_dvd_v1
      simpa using h_sub
    exact hy_ndvd (Int.natCast_dvd_natCast.mp h_yz)
  have hv_eq : BealeCollatz.TrustedCore.nu2 (3 * x + 1) = v :=
    nu2_eq_of_dvd_not_dvd (3 * x + 1) v (by omega) h_dvd_v h_ndvd_v1
  refine \u27e8hv_eq, ?_\u27e9
  obtain \u27e8q, hq\u27e9 := h_diff_dvd
''']

# 5. Restore theorem_67 proof + theorem_121b header (lines 446..449)
lines[445:449] = ['''  constructor
  \u00b7 rw [Nat.add_comm (3 * x) 1, Nat.gcd_add_mul_left_right, Nat.gcd_one_right]
  \u00b7 rw [Nat.gcd_add_mul_left_right, Nat.gcd_one_right]

open BealeCollatz.TrustedCore BealeCollatz.Theorems54to74

theorem theorem_121b_beale_complete_collatz_from_zero_cliff_stay_outside
    (h_ext31 : \u2200 y : \u2115, 3 \u2264 y \u2192 Odd y \u2192 \u00ac inMod57EightClasses y \u2192 31 \u2264 cumNu2 y 19)
    (h_zero_cliff_stay_outside : \u2200 n\u2080 : \u2115, 3 \u2264 n\u2080 \u2192 Odd n\u2080 \u2192 inMod57EightClasses n\u2080 \u2192
      \u2203 k : \u2115, 1 \u2264 k \u2227
        (\u2200 i < k, inMod57EightClasses (BealeCollatz.TrustedCore.syracuseIter (i * 19) n\u2080)) \u2227
        (\u2200 j < 7, \u2200 i < k,
          \u00ac inMod57EightClasses (BealeCollatz.TrustedCore.syracuseIter (i * 19)
            (BealeCollatz.TrustedCore.syracuseIter (j * (19 * k))
              (BealeCollatz.TrustedCore.syracuseIter (19 * k) n\u2080))))) :
''']

open(p, 'w', encoding='utf-8').writelines(lines)
print("ALL 5 BLOCKS PATCHED SUCCESSFULLY!")

p = 'BealeCollatz/OrbitFejerCancel.lean'
text = open(p, encoding='utf-8').read()

old_597 = '    obtain \u27e8h_nu_S, h_iter_S\u27e9 := ih (A + v) (by omega) h_c'
new_597 = '    obtain \u27e8h_nu_S, h_iter_S\u27e9 := @ih (A + v) (by omega) h_c'
assert old_597 in text, "Block 597 not found"
text = text.replace(old_597, new_597, 1)

start = text.index('def verifyMod68Step38Exit : Bool :=')

part1 = '''def nu2Comp : \u2115 \u2192 \u2115 \u2192 \u2115
  | 0, _ => 0
  | fuel + 1, m => if m % 2 = 0 then 1 + nu2Comp fuel (m / 2) else 0

def syracuseOddComp (z : \u2115) : \u2115 :=
  (3 * z + 1) / 2 ^ nu2Comp 200 (3 * z + 1)

def syracuseIterComp : \u2115 \u2192 \u2115 \u2192 \u2115
  | 0, z => z
  | S + 1, z => syracuseIterComp S (syracuseOddComp z)

def cumNu2Comp (n : \u2115) : \u2115 \u2192 \u2115
  | 0 => 0
  | S + 1 => cumNu2Comp n S + nu2Comp 200 (3 * syracuseIterComp S n + 1)

theorem nu2Comp_eq_nu2 (fuel m : \u2115) (hm : m \u2260 0) (hlt : m < 2 ^ fuel) :
    nu2Comp fuel m = BealeCollatz.TrustedCore.nu2 m := by
  induction fuel generalizing m with
  | zero =>
    simp at hlt; omega
  | succ fuel ih =>
    simp only [nu2Comp]
    split_ifs with heven
    \u00b7 obtain \u27e8k, rfl\u27e9 := Nat.dvd_of_mod_eq_zero heven
      have hk_ne : k \u2260 0 := by omega
      have hk_lt : k < 2 ^ fuel := by rw [pow_succ'] at hlt; omega
      have h_div : (2 * k) / 2 = k := Nat.mul_div_cancel_left k (by decide)
      rw [h_div, ih k hk_ne hk_lt]
      unfold BealeCollatz.TrustedCore.nu2
      rw [if_neg hm, if_neg hk_ne]
      have h_fact : Fact (Nat.Prime 2) := \u27e8Nat.prime_two\u27e9
      rw [padicValNat.mul (by decide : 2 \u2260 0) hk_ne, padicValNat.self (by decide : 1 < 2)]
      omega
    \u00b7 unfold BealeCollatz.TrustedCore.nu2
      rw [if_neg hm]
      have h_ndvd : \u00ac 2 ^ 1 \u2223 m := by omega
      have h_le : padicValNat 2 m < 1 := by
        by_contra h_ge; push_neg at h_ge
        exact h_ndvd ((padicValNat_dvd_iff_le hm).mpr h_ge)
      omega
'''
part2 = '''
theorem syracuseComp_eq_bridge (r' : \u2115) (hr'_odd : Odd r') (hr'_lt : r' < 2 ^ 68) :
    \u2200 S \u2264 38,
      syracuseIterComp S r' = BealeCollatz.TrustedCore.syracuseIter S r' \u2227
      cumNu2Comp r' S = cumNu2 r' S \u2227
      BealeCollatz.TrustedCore.syracuseIter S r' < 2 ^ (68 + 2 * S) := by
  have h_step_odd : \u2200 z : \u2115, Odd z \u2192 Odd (BealeCollatz.TrustedCore.syracuseOdd z) := by
    intro z hz
    unfold BealeCollatz.TrustedCore.syracuseOdd BealeCollatz.TrustedCore.nu2
    set v := padicValNat 2 (3 * z + 1)
    have hne : 3 * z + 1 \u2260 0 := by omega
    have hdvd : 2 ^ v \u2223 3 * z + 1 := pow_padicValNat_dvd
    have hndvd : \u00ac 2 ^ (v + 1) \u2223 3 * z + 1 := by
      intro h; have := (padicValNat_dvd_iff_le hne).mp h; omega
    obtain \u27e8c, hc\u27e9 := hdvd
    have hdiv : (3 * z + 1) / 2 ^ v = c := by rw [hc]; exact Nat.mul_div_cancel_left c (by positivity)
    rw [if_neg hne, hdiv, Nat.odd_iff]
    by_contra h_not_odd
    have hc_even : 2 \u2223 c := by omega
    obtain \u27e8d, rfl\u27e9 := hc_even
    apply hndvd; refine \u27e8d, ?_\u27e9; rw [pow_succ]; linarith
  have h_syr_succ : \u2200 k z : \u2115, Odd z \u2192
      BealeCollatz.TrustedCore.syracuseIter (k + 1) z =
      BealeCollatz.TrustedCore.syracuseOdd (BealeCollatz.TrustedCore.syracuseIter k z) := by
    intro k; induction k with
    | zero => intro z _; rfl
    | succ k ihk =>
      intro z hz; simp only [BealeCollatz.TrustedCore.syracuseIter]
      exact ihk (BealeCollatz.TrustedCore.syracuseOdd z) (h_step_odd z hz)
  have h_comp_succ : \u2200 k z : \u2115,
      syracuseIterComp (k + 1) z = syracuseOddComp (syracuseIterComp k z) := by
    intro k; induction k with
    | zero => intro z; rfl
    | succ k ihk =>
      intro z; simp only [syracuseIterComp]; exact ihk (syracuseOddComp z)
  intro S hS
  induction S with
  | zero => refine \u27e8rfl, rfl, ?_\u27e9; simpa using hr'_lt
  | succ S ih =>
    obtain \u27e8h_it, h_cum, h_bd\u27e9 := ih (by omega)
    have h_m_ne : 3 * BealeCollatz.TrustedCore.syracuseIter S r' + 1 \u2260 0 := by omega
    have h_m_lt200 : 3 * BealeCollatz.TrustedCore.syracuseIter S r' + 1 < 2 ^ 200 := by
      have h_pow_le : 2 ^ (68 + 2 * S + 2) \u2264 2 ^ 200 := Nat.pow_le_pow_right (by decide) (by omega)
      have h_4 : 3 * BealeCollatz.TrustedCore.syracuseIter S r' + 1 < 4 * 2 ^ (68 + 2 * S) := by omega
      have h_eq4 : 4 * 2 ^ (68 + 2 * S) = 2 ^ (68 + 2 * S + 2) := by rw [pow_add]; norm_num; ring
      omega
    have h_nu_eq : nu2Comp 200 (3 * syracuseIterComp S r' + 1) =
        BealeCollatz.TrustedCore.nu2 (3 * BealeCollatz.TrustedCore.syracuseIter S r' + 1) := by
      rw [h_it]; exact nu2Comp_eq_nu2 200 (3 * BealeCollatz.TrustedCore.syracuseIter S r' + 1) h_m_ne h_m_lt200
    have h_odd_step : syracuseOddComp (syracuseIterComp S r') =
        BealeCollatz.TrustedCore.syracuseOdd (BealeCollatz.TrustedCore.syracuseIter S r') := by
      unfold syracuseOddComp BealeCollatz.TrustedCore.syracuseOdd; rw [h_nu_eq, h_it]
    refine \u27e8?_, ?_, ?_\u27e9
    \u00b7 rw [h_comp_succ, h_syr_succ S r' hr'_odd, h_odd_step]
    \u00b7 simp only [cumNu2Comp, cumNu2]; rw [h_cum, h_nu_eq]
    \u00b7 rw [h_syr_succ S r' hr'_odd]; unfold BealeCollatz.TrustedCore.syracuseOdd
      have h_div_le : (3 * BealeCollatz.TrustedCore.syracuseIter S r' + 1) /
          2 ^ BealeCollatz.TrustedCore.nu2 (3 * BealeCollatz.TrustedCore.syracuseIter S r' + 1) \u2264
          3 * BealeCollatz.TrustedCore.syracuseIter S r' + 1 := Nat.div_le_self _ _
      have h_pow_next : 2 ^ (68 + 2 * (S + 1)) = 4 * 2 ^ (68 + 2 * S) := by
        have : 68 + 2 * (S + 1) = (68 + 2 * S) + 2 := by omega
        rw [this, pow_add]; norm_num; ring
      omega
'''

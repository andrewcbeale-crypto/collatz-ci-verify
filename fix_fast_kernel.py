p = 'BealeCollatz/OrbitFejerCancel.lean'
text = open(p, encoding='utf-8').read()
start = text.index('def nu2Comp :')
end = text.index('  have h_pow19 : (524288 :')

fast_code = '''def nu2Fast : \u2115 \u2192 \u2115 \u2192 \u2115
  | 0, _ => 0
  | fuel + 1, m =>
    if m % 65536 = 0 then 16 + nu2Fast fuel (m / 65536)
    else if m % 256 = 0 then 8 + nu2Fast fuel (m / 256)
    else if m % 16 = 0 then 4 + nu2Fast fuel (m / 16)
    else if m % 4 = 0 then 2 + nu2Fast fuel (m / 4)
    else if m % 2 = 0 then 1 + nu2Fast fuel (m / 2)
    else 0

def syracuseOddComp (z : \u2115) : \u2115 :=
  (3 * z + 1) / 2 ^ nu2Fast 10 (3 * z + 1)

def syracuseIterComp : \u2115 \u2192 \u2115 \u2192 \u2115
  | 0, z => z
  | S + 1, z => syracuseIterComp S (syracuseOddComp z)

def cumNu2Comp (n : \u2115) : \u2115 \u2192 \u2115
  | 0 => 0
  | S + 1 => cumNu2Comp n S + nu2Fast 10 (3 * syracuseIterComp S n + 1)

theorem padicValNat_two_pow_mul (k c : \u2115) (hc : c \u2260 0) :
    padicValNat 2 (2 ^ k * c) = k + padicValNat 2 c := by
  have h_fact : Fact (Nat.Prime 2) := \u27e8Nat.prime_two\u27e9
  have h2k : (2 ^ k : \u2115) \u2260 0 := pow_ne_zero k (by decide)
  rw [padicValNat.mul h2k hc, padicValNat.prime_pow]

theorem nu2Fast_eq_nu2 (fuel m : \u2115) (hm : m \u2260 0) (hlt : m < 2 ^ (16 * fuel)) :
    nu2Fast fuel m = BealeCollatz.TrustedCore.nu2 m := by
  induction fuel generalizing m with
  | zero => simp at hlt; omega
  | succ fuel ih =>
    have hpow_step : 2 ^ (16 * (fuel + 1)) = 65536 * 2 ^ (16 * fuel) := by
      have : 16 * (fuel + 1) = 16 + 16 * fuel := by omega
      rw [this, pow_add]; norm_num
    simp only [nu2Fast]
    split_ifs with h16 h8 h4 h2 h1
    \u00b7 obtain \u27e8c, rfl\u27e9 := Nat.dvd_of_mod_eq_zero h16; have hc : c \u2260 0 := by omega
      rw [Nat.mul_div_cancel_left c (by decide), ih c hc (by omega)]
      unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hm, if_neg hc]
      have h16eq : 65536 * c = 2 ^ 16 * c := by norm_num
      rw [h16eq, padicValNat_two_pow_mul 16 c hc]
    \u00b7 obtain \u27e8c, rfl\u27e9 := Nat.dvd_of_mod_eq_zero h8; have hc : c \u2260 0 := by omega
      rw [Nat.mul_div_cancel_left c (by decide), ih c hc (by omega)]
      unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hm, if_neg hc]
      have h8eq : 256 * c = 2 ^ 8 * c := by norm_num
      rw [h8eq, padicValNat_two_pow_mul 8 c hc]
    \u00b7 obtain \u27e8c, rfl\u27e9 := Nat.dvd_of_mod_eq_zero h4; have hc : c \u2260 0 := by omega
      rw [Nat.mul_div_cancel_left c (by decide), ih c hc (by omega)]
      unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hm, if_neg hc]
      have h4eq : 16 * c = 2 ^ 4 * c := by norm_num
      rw [h4eq, padicValNat_two_pow_mul 4 c hc]
    \u00b7 obtain \u27e8c, rfl\u27e9 := Nat.dvd_of_mod_eq_zero h2; have hc : c \u2260 0 := by omega
      rw [Nat.mul_div_cancel_left c (by decide), ih c hc (by omega)]
      unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hm, if_neg hc]
      have h2eq : 4 * c = 2 ^ 2 * c := by norm_num
      rw [h2eq, padicValNat_two_pow_mul 2 c hc]
    \u00b7 obtain \u27e8c, rfl\u27e9 := Nat.dvd_of_mod_eq_zero h1; have hc : c \u2260 0 := by omega
      rw [Nat.mul_div_cancel_left c (by decide), ih c hc (by omega)]
      unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hm, if_neg hc]
      have h1eq : 2 * c = 2 ^ 1 * c := by norm_num
      rw [h1eq, padicValNat_two_pow_mul 1 c hc]
    \u00b7 unfold BealeCollatz.TrustedCore.nu2; rw [if_neg hm]
      have h_ndvd : \u00ac 2 ^ 1 \u2223 m := by omega
      have h_le : padicValNat 2 m < 1 := by
        by_contra h_ge; push_neg at h_ge
        exact h_ndvd ((padicValNat_dvd_iff_le hm).mpr h_ge)
      omega

namespace BealeCollatz.Step38

def nu2Fast : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m =>
    if m % 65536 = 0 then 16 + nu2Fast fuel (m / 65536)
    else if m % 256 = 0 then 8 + nu2Fast fuel (m / 256)
    else if m % 16 = 0 then 4 + nu2Fast fuel (m / 16)
    else if m % 4 = 0 then 2 + nu2Fast fuel (m / 4)
    else if m % 2 = 0 then 1 + nu2Fast fuel (m / 2)
    else 0

def syracuseOddComp (z : Nat) : Nat := (3 * z + 1) >>> nu2Fast 10 (3 * z + 1)

def syracuseIterComp : Nat → Nat → Nat
  | 0, z => z
  | S + 1, z => syracuseIterComp S (syracuseOddComp z)

def cumNu2Comp (n : Nat) : Nat → Nat
  | 0 => 0
  | S + 1 => cumNu2Comp n S + nu2Fast 10 (3 * syracuseIterComp S n + 1)

def checkSingleLift (r q : Nat) : Bool :=
  let r' := r + q * 144115188075855872
  let rem := syracuseIterComp 38 r' % 524288
  (19 + cumNu2Comp r' 38 ≤ 68) && (rem != 258207 && rem != 520351 && rem != 231583)

def verifyRange (r : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, q => if checkSingleLift r q then verifyRange r k (q + 1) else false

def verifyClassStep38Exit (r : Nat) : Bool :=
  verifyRange r 2048 0


theorem verifyRange_append (r a b s : Nat) :
    verifyRange r a s = true → verifyRange r b (s + a) = true → verifyRange r (a + b) s = true := by
  induction a generalizing s with
  | zero =>
    intro _ hb
    simpa using hb
  | succ a ih =>
    unfold verifyRange
    split_ifs with hc
    · intro ha hb
      have h_eq : s + (a + 1) = (s + 1) + a := by omega
      rw [h_eq] at hb
      have h_step : a + 1 + b = (a + b) + 1 := by omega
      rw [h_step]
      unfold verifyRange
      rw [if_pos hc]
      exact ih (s + 1) ha hb
    · intro hfalse; cases hfalse


theorem verifyRange_append (r a b s : Nat) :
    verifyRange r a s = true → verifyRange r b (s + a) = true → verifyRange r (a + b) s = true := by
  induction a generalizing s with
  | zero =>
    intro _ hb
    simpa using hb
  | succ a ih =>
    unfold verifyRange
    split_ifs with hc
    · intro ha hb
      have h_eq : s + (a + 1) = (s + 1) + a := by omega
      rw [h_eq] at hb
      have h_step : a + 1 + b = (a + b) + 1 := by omega
      rw [h_step]
      unfold verifyRange
      rw [if_pos hc]
      exact ih (s + 1) ha hb
    · intro hfalse; cases hfalse

end BealeCollatz.Step38



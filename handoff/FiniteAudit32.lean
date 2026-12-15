import FiniteModel32

/-! Supplement I. A missing arrival has time 32. In particular (32,32)
encodes silence. The second release is strictly later whenever present. -/

namespace TrafficShaping.Audit32

def inputsFrom (a : Nat) : List (Nat × Nat) := (a, 32) :: pairsFrom a

def inputs : List (Nat × Nat) := ((List.range 33).map inputsFrom).flatten

/-- The immediate label of Padded control, in immediate mode from slot zero. -/
def padLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, y, _ => y
  | fuel + 1, t, a, b, y, u =>
    if t = a ∨ t = b ∨ 32 - t = 8 - u then
      padLoop fuel (t+1) a b (y ||| 2^t) (u+1)
    else padLoop fuel (t+1) a b y u

def padMask (a b : Nat) : Nat := padLoop 32 0 a b 0 0

def paddedOutputs (a b : Nat) : List Nat := padMask a b :: List.replicate 9 timerMask

/-- At N = 20 the extra ten labels always follow the same timer. -/
def outputs (extra a b : Nat) : List Nat :=
  (List.range 10).map (fullMask a b) ++ List.replicate extra timerMask

/-- Positive part of the lost output counts, summed once per distinct
idle output. Division by the number of labels gives the TV statistic. -/
def lost {α : Type} [BEq α] (idle active : List α) : Nat :=
  idle.eraseDups.foldl (fun s w ↦ s + (idle.count w - active.count w)) 0

/-- Tests actual start count, existence of FIFO starts, order and delay. -/
def service (a b w bound : Nat) : Bool :=
  let slots := slotsFrom 32 0 w
  w < 2^32 && slots.length == 8 &&
  (a == 32 ||
    match firstGe a slots with
    | none => false
    | some s =>
      a ≤ s && s ≤ a + bound && (b == 32 ||
        match firstGe b (after s slots) with
        | none => false
        | some r => s < r && b ≤ r && r ≤ b + bound))

/-- After removing the last arrival, compare all bits strictly before it. -/
def beforeLast (f : Nat → Nat → Nat) (a b : Nat) : Bool :=
  if b < 32 then f a b % 2^b == f a 32 % 2^b
  else f a b % 2^a == f 32 32 % 2^a

def labelOK (a b l : Nat) : Bool :=
  let w := fullMask a b l
  service a b w 7 &&
    beforeLast (fun x y ↦ fullMask x y l) a b &&
    (!isSwitch a b l || (w == wordAt 5 && wordAt l % 2^b == wordAt 5 % 2^b))

def inputOK (p : Nat × Nat) : Bool :=
  let a := p.1
  let b := p.2
  (List.range 10).all (labelOK a b) &&
    service a b timerMask 7 &&
    service a b (padMask a b) 0 &&
    beforeLast padMask a b &&
    lost (outputs 0 32 32) (outputs 0 a b) == (if a < 30 then 1 else 0) &&
    lost (outputs 10 32 32) (outputs 10 a b) == (if a < 30 then 1 else 0) &&
    lost (paddedOutputs 32 32) (paddedOutputs a b) == (if a < 24 then 1 else 0)

/-- At most eight inputs per kernel reduction. -/
def batch (a i : Nat) : Bool :=
  (((inputsFrom a).drop (8*i)).take 8).all inputOK

end TrafficShaping.Audit32

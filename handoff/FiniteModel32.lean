/-!
  Small, executable kernel certificates for the 32-slot comparison in the
  paper.  The definitions below deliberately use only `Nat` and lists: the
  finite computation can be checked by the kernel one group at a time.
-/

namespace TrafficShaping

def timer32 : List Nat := [4, 8, 12, 17, 21, 25, 30, 31]

def words32 : List Nat :=
  [0xC2211084, 0xC1084448, 0xC2210888, 0xC2222108, 0xC2221110,
   0xC2222110, 0xC4222110, 0xC4422110, 0xC4442110, 0xC4444420]

def first32 : List Nat :=
  ("999035910551248110781168811285").toList.map (fun c => c.toNat - '0'.toNat)

def bit (w t : Nat) : Bool := (w &&& (2^t)) ≠ 0

def pairList : List (Nat × Nat) :=
  ((List.range 32).map (fun a =>
    (List.range (32 - (a + 1))).map (fun k => (a, a + 1 + k)))).flatten

def wordAt (i : Nat) : Nat := (words32.getD i 0)
def firstAt (i : Nat) : Nat := (first32.getD i 99)

def isSwitch (a b label : Nat) : Bool :=
  (a = 5 ∨ a = 9 ∨ a = 10) &&
    ((label = 8 ∧ b ≤ 17 ∧ (a ≠ 5 ∨ b ≥ 14)) ∨
     (label = 7 ∧ 18 ≤ b ∧ b ≤ 21) ∨
     (label = 6 ∧ 22 ≤ b ∧ b ≤ 25))

/- The loop carries the planned mask, the output mask and its number of
   starts.  Only the two arrival times are needed because the experiment has
   at most two reports. -/
def fullLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, y, _, _ => y
  | fuel + 1, t, a, b, label, plan, y, u, _ =>
      let here := (t = a ∨ t = b)
      let plan' := if t = b && isSwitch a b label then wordAt 5 else plan
      let immediate := a ≤ t && label = firstAt a && a < 30
      let send := if immediate then here || (32 - t = 8 - u) else bit plan' t
      if send then fullLoop fuel (t + 1) a b label plan' (y ||| 2^t) (u+1) 0
      else fullLoop fuel (t + 1) a b label plan' y u 0

def fullMask (a b label : Nat) : Nat :=
  fullLoop 32 0 a b label (wordAt label) 0 0 0

def slotsFrom : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, t, w => if bit w t then t :: slotsFrom fuel (t+1) w else slotsFrom fuel (t+1) w

def firstGe : Nat → List Nat → Option Nat
  | _, [] => none
  | a, t :: ts => if a ≤ t then some t else firstGe a ts

def after (x : Nat) : List Nat → List Nat
  | [] => []
  | t :: ts => if t = x then ts else after x ts

def pairWait (w a b : Nat) : Nat :=
  match firstGe a (slotsFrom 32 0 w) with
  | none => 1000
  | some s =>
      match firstGe b (after s (slotsFrom 32 0 w)) with
      | none => 1000
      | some r => (s - a) + (r - b)

def timerMask : Nat := timer32.foldl (fun z t => z ||| 2^t) 0

def paddedWait (a b : Nat) : Nat := 9 * pairWait timerMask a b

def fullPairWait (a b : Nat) : Nat :=
  (List.range 10).foldl (fun z label => z + pairWait (fullMask a b label) a b) 0

def allPairWait (f : Nat → Nat → Nat) : Nat :=
  pairList.foldl (fun z p => z + f p.1 p.2) 0

def fullTotal : Nat := allPairWait fullPairWait
def paddedTotal : Nat := allPairWait paddedWait

/-- Group exactly the same pairs as in pairList by first arrival. -/
def pairsFrom (a : Nat) : List (Nat × Nat) :=
  (List.range (32 - (a + 1))).map (fun k ↦ (a, a + 1 + k))

def waitsFrom (a : Nat) : List Nat :=
  (pairsFrom a).map (fun p ↦ fullPairWait p.1 p.2)

end TrafficShaping

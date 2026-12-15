import GapBound
import Timer
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! The timer is given by differences of the number of short gaps so far.
Indices in a list start at zero. The last, one-slot gap is implicit. -/

namespace Handoff.Gap
open TrafficShaping.Timer

/-- Count the short gaps among the first j gaps, including gap j (one-based). -/
def tally (n j : ℕ) : ℤ :=
  if j ≤ 1 then 0 else if j ≤ 1 + n / 2 then 1 else if j ≤ 1 + n then 2
  else if j ≤ 1 + 3*n / 2 then 3 else 4

def deficit (n i : ℕ) := tally n (i+1) - tally n i

def timer (n : ℕ) := (List.range (2*n+1)).map (deficit n)

theorem deficit_cases {n : ℕ} (hn : 3 ≤ n) (i : ℕ) :
    deficit n i = 0 ∨ deficit n i = 1 := by
  unfold deficit tally
  split_ifs <;> omega

theorem short_iff {n : ℕ} (hn : 3 ≤ n) (i : ℕ) :
    deficit n i = 1 ↔ ∃ k : ℕ, k ≤ 3 ∧ i + 1 = 2 + k*n / 2 := by
  have e : deficit n i = 1 ↔ i = 1 ∨ i = 1+n/2 ∨ i = 1+n ∨ i = 1+3*n/2 := by
    unfold deficit tally
    split_ifs <;> omega
  rw [e]
  constructor
  · rintro (h|h|h|h)
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨2, by omega, by omega⟩
    · exact ⟨3, by omega, by omega⟩
  · rintro ⟨k, hk, hi⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> omega

@[simp] theorem timer_length (n : ℕ) : (timer n).length = 2*n+1 := by simp [timer]

theorem timer_prefix (n j : ℕ) (hj : j ≤ 2*n+1) :
    ((timer n).take j).sum = tally n j := by
  rw [timer, ← List.map_take, List.take_range, min_eq_left hj]
  unfold deficit
  rw [List.sum_range_sub]
  simp [tally]

theorem timer_sum {n : ℕ} (hn : 3 ≤ n) : (timer n).sum = 4 := by
  have h := timer_prefix n (2*n+1) le_rfl
  rw [List.take_of_length_le (timer_length n).le] at h
  rw [h]
  unfold tally
  split_ifs <;> omega

def Binary (xs : List ℤ) := ∀ x ∈ xs, x = 0 ∨ x = 1

theorem timer_binary {n : ℕ} (hn : 3 ≤ n) : Binary (timer n) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact deficit_cases hn i

theorem timer_entry {n i : ℕ} (hi : i < 2*n+1) :
    (timer n)[i]? = some (deficit n i) := by
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp [timer]

theorem isolated {n : ℕ} (hn : 4 ≤ n) (i : ℕ) (h : (timer n)[i]? = some 1) :
    (timer n)[i+1]? = some 0 := by
  have hi := (List.getElem?_eq_some_iff.mp h).choose
  rw [timer_length] at hi
  rw [timer_entry hi] at h
  have h1 := (short_iff (by omega : 3 ≤ n) i).mp (Option.some.inj h)
  obtain ⟨k, hk, hki⟩ := h1
  have keys : i = 1 ∨ i = 1+n/2 ∨ i = 1+n ∨ i = 1+3*n/2 := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> omega
  rw [timer_entry (by omega : i+1 < 2*n+1)]
  unfold deficit tally
  split_ifs <;> simp only [Option.some.injEq] <;> omega

lemma zero_correction (H : ℤ) (xs : List ℤ) (bin : Binary xs)
    (sep : ∀ i : ℕ, xs[i]? = some 1 → xs[i+1]? = some 0) : correction H xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have step := ih (fun y hy ↦ bin y (List.mem_cons_of_mem _ hy))
      (fun i hi ↦ sep (i+1) (by simpa using hi))
    rw [correction, step]
    rcases bin x (by simp) with rfl | rfl
    · simp [pen]
    · have h := sep 0 (by simp)
      have e : next xs = 0 := by cases xs <;> simp_all [next]
      simp [pen, e]

theorem timer_three : timer 3 = [0,1,1,0,1,1,0] := by decide

theorem timer_cost {n : ℕ} (hn : 3 ≤ n) :
    cost (10*n+2) (timer n) = optimum n := by
  by_cases he : n = 3
  · subst n
    rw [timer_three]
    decide
  have head : next (timer n) = 0 := by
    simp [timer, List.range_succ_eq_map, next, deficit, tally]
  rw [excess n (timer_length n) (timer_sum hn), head,
    zero_correction _ _ (timer_binary hn) (isolated (by omega : 4 ≤ n))]
  simp [optimum, he]

theorem timer_optimal {n : ℕ} (hn : 3 ≤ n) (xs : List ℤ)
    (len : xs.length = 2*n+1) (sum : xs.sum = 4) (ok : ∀ x ∈ xs, x ≤ 4) :
    cost (10*n+2) (timer n) ≤ cost (10*n+2) xs := by
  rw [timer_cost hn]
  exact lower n hn xs len sum ok

/-- Width of an interval ending at a tick. The last interval has width one. -/
def width (x : ℤ) := (5-x).toNat

def Valid (xs : List ℤ) := ∀ x ∈ xs, x ≤ 4

lemma Binary.valid {xs : List ℤ} (h : Binary xs) : Valid xs := by
  intro x hx
  rcases h x hx with rfl|rfl <;> decide

lemma Valid.tail {x : ℤ} {xs : List ℤ} (v : Valid (x :: xs)) : Valid xs :=
  fun _ hy ↦ v _ (List.mem_cons_of_mem _ hy)

lemma Binary.tail {x : ℤ} {xs : List ℤ} (v : Binary (x :: xs)) : Binary xs :=
  fun _ hy ↦ v _ (List.mem_cons_of_mem _ hy)

lemma Valid.head {x : ℤ} {xs : List ℤ} (v : Valid (x :: xs)) : x ≤ 4 := v x (by simp)

lemma width_pos {x : ℤ} (hx : x ≤ 4) : 0 < width x := by unfold width; omega

def span : List ℤ → ℕ
  | [] => 1
  | x :: xs => width x + span xs

def tick : List ℤ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => width x - 1
  | x :: xs, i+1 => width x + tick xs i

def gap (xs : List ℤ) (i : ℕ) := width (xs[i]?.getD 4)

theorem span_eq {xs : List ℤ} (v : Valid xs) :
    (span xs : ℤ) = 5 * xs.length - xs.sum + 1 := by
  induction xs with
  | nil => simp [span]
  | cons x xs ih =>
    rw [span, Nat.cast_add, ih v.tail, List.length_cons, List.sum_cons]
    have := v.head
    unfold width
    omega

theorem timer_span {n : ℕ} (hn : 3 ≤ n) : span (timer n) = horizon n := by
  have h := span_eq (timer_binary hn).valid
  rw [timer_length, timer_sum hn] at h
  unfold horizon
  omega

theorem tick_last {xs : List ℤ} (v : Valid xs) :
    tick xs xs.length + 1 = span xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.length_cons, tick, span, Nat.add_assoc, ih v.tail]

theorem tick_gap {xs : List ℤ} (v : Valid xs) (i : ℕ) (hi : i < xs.length) :
    tick xs (i+1) = tick xs i + gap xs (i+1) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      have hx := width_pos v.head
      cases xs with
      | nil => simp [tick, gap, show width 4 = 1 by decide]; omega
      | cons y ys =>
        have hy := width_pos v.tail.head
        simp [tick, gap]
        omega
    | succ i =>
      rw [tick, tick, ih v.tail i (by simpa using hi), ← Nat.add_assoc]
      simp [gap]

theorem tick_first {xs : List ℤ} (v : Valid xs) : tick xs 0 + 1 = gap xs 0 := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have := width_pos v.head
    simp [tick, gap]
    omega

theorem binary_gaps {xs : List ℤ} (bin : Binary xs) (i : ℕ) :
    1 ≤ gap xs i ∧ gap xs i ≤ 5 := by
  unfold gap
  cases h : xs[i]? with
  | none => decide
  | some x =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
    rcases bin _ (List.getElem_mem hi) with e|e <;> rw [e] <;> decide

theorem timer_feasible_gaps {n : ℕ} (hn : 3 ≤ n) (i : ℕ) :
    1 ≤ gap (timer n) i ∧ gap (timer n) i ≤ 9 ∧
    gap (timer n) i + gap (timer n) (i+1) ≤ 10 := by
  have := binary_gaps (timer_binary hn) i
  have := binary_gaps (timer_binary hn) (i+1)
  omega

theorem tick_prefix {xs : List ℤ} (v : Valid xs) (i : ℕ) (hi : i < xs.length) :
    (tick xs i : ℤ) = 4 + 5*i - (xs.take (i+1)).sum := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx := v.head
    cases i with
    | zero =>
      simp [tick, width]
      omega
    | succ i =>
      rw [tick, Nat.cast_add, ih v.tail i (by simpa using hi)]
      simp only [List.take_succ_cons, List.sum_cons, width]
      omega

lemma tally_bounds {n i : ℕ} (hn : 3 ≤ n) (hi : i ≤ 2*n) :
    2*(i:ℤ) ≤ tally n (i+1) * n ∧ tally n (i+1) * n < 2*i + (n:ℤ) := by
  unfold tally
  split_ifs <;> omega

/-- Literal floor formula in the paper, with tick index i starting at zero. -/
theorem timer_tick {n : ℕ} (hn : 3 ≤ n) (i : ℕ) (hi : i ≤ 2*n) :
    (tick (timer n) i : ℤ) = ⌊4 + (i:ℝ) * (5 - 2 / n)⌋ := by
  rw [tick_prefix (timer_binary hn).valid i (by rw [timer_length]; omega),
    timer_prefix n _ (by omega)]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨lo, hi'⟩ := tally_bounds hn hi
  have a : 2*(i:ℝ) ≤ (tally n (i+1) : ℝ) * n := by exact_mod_cast lo
  have b : (tally n (i+1) : ℝ) * n < 2*(i:ℝ) + n := by exact_mod_cast hi'
  symm
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> field_simp <;> linarith

theorem timer_final {n : ℕ} (hn : 3 ≤ n) :
    tick (timer n) (2*n) = horizon n - 2 ∧ tick (timer n) (2*n+1) = horizon n - 1 := by
  have a := tick_last (timer_binary hn).valid
  rw [timer_length, timer_span hn] at a
  have b := tick_gap (timer_binary hn).valid (2*n) (by simp)
  have e : gap (timer n) (2*n+1) = 1 := by
    rw [gap, List.getElem?_eq_none (by simp)]
    rfl
  omega

#print axioms timer_tick
#print axioms timer_final
#print axioms timer_feasible_gaps
#print axioms timer_cost
#print axioms timer_optimal

end Handoff.Gap

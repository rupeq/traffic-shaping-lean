import TimerAttain

/-! Earliest free ticks for one and two reports. Times are relative to the
start of the current list of intervals. -/

namespace Handoff.Gap
open TrafficShaping.Timer

def IsTick (xs : List ℤ) (t : ℕ) := ∃ i ≤ xs.length, tick xs i = t

def first : List ℤ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, a => if a < width x then width x - 1 else width x + first xs (a - width x)

def second (xs : List ℤ) (a b : ℕ) := first xs (max b (first xs a + 1))

def Earliest (xs : List ℤ) (a s : ℕ) : Prop :=
  IsTick xs s ∧ a ≤ s ∧ s < span xs ∧ ∀ t, IsTick xs t → a ≤ t → s ≤ t

lemma span_pos (xs : List ℤ) : 0 < span xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => rw [span]; omega

lemma tick_cons_iff (x : ℤ) (xs : List ℤ) (t : ℕ) :
    IsTick (x :: xs) t ↔ t = width x - 1 ∨ ∃ u, IsTick xs u ∧ t = width x + u := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.length_cons] at hi
    cases i with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨tick xs i, ⟨i, by omega, rfl⟩, rfl⟩
  · rintro (rfl | ⟨u, ⟨i, hi, rfl⟩, rfl⟩)
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · exact ⟨i+1, Nat.succ_le_succ hi, rfl⟩

theorem tick_ordered {xs : List ℤ} (v : Valid xs) {i j : ℕ}
    (lt : i < j) (hj : j ≤ xs.length) : tick xs i < tick xs j := by
  induction xs generalizing i j with
  | nil => simp at hj; omega
  | cons x xs ih =>
    rw [List.length_cons] at hj
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => rw [tick, tick]; have := width_pos v.head; omega
      | succ i =>
        rw [tick, tick]
        exact Nat.add_lt_add_left (ih v.tail (by omega : i < j) (by omega)) _

theorem first_spec {xs : List ℤ} (v : Valid xs) {a : ℕ} (ha : a < span xs) :
    Earliest xs a (first xs a) := by
  induction xs generalizing a with
  | nil =>
    rw [span] at ha
    exact ⟨⟨0, le_rfl, rfl⟩, by rw [first]; omega, by rw [first, span]; omega,
      fun t _ _ ↦ Nat.zero_le t⟩
  | cons x xs ih =>
    rw [span] at ha
    have hx := width_pos v.head
    rw [first, Earliest, tick_cons_iff, span]
    split
    · refine ⟨Or.inl rfl, by omega, by omega, ?_⟩
      intro t ht _
      rcases (tick_cons_iff _ _ _).mp ht with h | ⟨u, _, h⟩ <;> omega
    · obtain ⟨ht, hlo, hhi, hmin⟩ := ih v.tail (a := a - width x) (by omega)
      refine ⟨Or.inr ⟨_, ht, rfl⟩, by omega, by omega, ?_⟩
      intro t ht' hta
      rcases (tick_cons_iff _ _ _).mp ht' with h | ⟨u, hu, h⟩
      · omega
      · have := hmin u hu (by omega)
        omega

lemma first_before_last {xs : List ℤ} {a : ℕ} (ha : a + 1 < span xs) :
    first xs a + 1 < span xs := by
  induction xs generalizing a with
  | nil => rw [span] at ha; omega
  | cons x xs ih =>
    rw [span] at ha
    rw [first, span]
    split
    · have := span_pos xs
      omega
    · have := ih (a := a - width x) (by omega)
      omega

theorem second_spec {xs : List ℤ} (v : Valid xs) {a b : ℕ} (hab : a < b)
    (hb : b < span xs) : Earliest xs (max b (first xs a + 1)) (second xs a b) := by
  apply first_spec v
  exact max_lt hb (first_before_last (by omega))

theorem first_bound {xs : List ℤ} (bin : Binary xs) (a : ℕ) :
    first xs a ≤ a + 4 := by
  induction xs generalizing a with
  | nil => rw [first]; omega
  | cons x xs ih =>
    rw [first]
    split
    · rcases bin x (by simp) with rfl|rfl <;> unfold width <;> omega
    · have := ih bin.tail (a - width x)
      omega

theorem second_bound {xs : List ℤ} (bin : Binary xs) {a b : ℕ} (hab : a < b) :
    second xs a b ≤ b + 8 := by
  unfold second
  have := first_bound bin a
  have := first_bound bin (max b (first xs a + 1))
  omega

/-- All arrival patterns with one or two distinct slots meet their deadlines.
The empty pattern needs no service. The second start is strictly later. -/
theorem timer_service {n : ℕ} (hn : 3 ≤ n) :
    (∀ a, a < horizon n → Earliest (timer n) a (first (timer n) a) ∧
      first (timer n) a ≤ a + 8) ∧
    (∀ a b, a < b → b < horizon n →
      Earliest (timer n) (max b (first (timer n) a + 1)) (second (timer n) a b) ∧
      first (timer n) a < second (timer n) a b ∧ b ≤ second (timer n) a b ∧
      second (timer n) a b ≤ b + 8) := by
  have bin := timer_binary hn
  rw [← timer_span hn]
  constructor
  · intro a ha
    exact ⟨first_spec bin.valid ha, by have := first_bound bin a; omega⟩
  · intro a b hab hb
    have s := second_spec bin.valid hab hb
    have := s.2.1
    exact ⟨s, by omega, by omega, second_bound bin hab⟩

/-- Even an assignment serving the reports in reverse order cannot improve
the total wait. -/
theorem fifo_min {xs : List ℤ} (v : Valid xs) {a b s t : ℕ}
    (hab : a < b) (hb : b < span xs) (hs : IsTick xs s) (ht : IsTick xs t)
    (ha : a ≤ s) (hbt : b ≤ t) (hne : s ≠ t) :
    first xs a - a + (second xs a b - b) ≤ s - a + (t - b) := by
  obtain ⟨_, h1, _, f⟩ := first_spec v (a := a) (by omega)
  obtain ⟨_, h2, _, g⟩ := second_spec v hab hb
  have fs := f s hs ha
  have ft := f t ht (by omega)
  rcases lt_or_gt_of_ne hne with h|h
  · have := g t ht (by omega)
    omega
  · have := g s hs (by omega)
    omega

#print axioms timer_service
#print axioms tick_ordered
#print axioms fifo_min
end Handoff.Gap

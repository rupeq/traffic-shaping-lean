import ToNPairFIFO
import ToN2Minimum

/-! The finite calendar of the timer, with service for every admissible input. -/

namespace Handoff.Slots.Window
open Finset TrafficShaping.Timer
noncomputable section

def timerCalendar (n : ℕ) : (pairWindow n).Calendar := by
  classical
  exact univ.filter fun t ↦ Gap.IsTick (Gap.timer n) t.val

variable {n : ℕ}

theorem mem_timerCalendar (t : Fin (pairWindow n).H) :
    t ∈ timerCalendar n ↔ Gap.IsTick (Gap.timer n) t.val := by
  classical
  simp [timerCalendar]

theorem timer_listed (t : Fin (pairWindow n).H) :
    t ∈ timerCalendar n ↔ Gap.Listed (Gap.tick (Gap.timer n)) (2 * n + 1) t.val := by
  rw [mem_timerCalendar, Gap.IsTick, Gap.timer_length, Gap.Listed]

/-- Exactly the ticks in the floor formula and the extra terminal tick. -/
theorem timerCalendar_formula (hn : 3 ≤ n) (t : Fin (pairWindow n).H) :
    t ∈ timerCalendar n ↔
      (∃ i : ℕ, i ≤ 2 * n ∧ (t.val : ℤ) = ⌊4 + (i : ℝ) * (5 - 2 / n)⌋) ∨
        t.val = horizon n - 1 := by
  rw [timer_listed, Gap.Listed]
  constructor
  · rintro ⟨i, hi, he⟩
    by_cases h : i ≤ 2 * n
    · exact Or.inl ⟨i, h, by rw [← he, Gap.timer_tick hn i h]⟩
    · have : i = 2 * n + 1 := by omega
      exact Or.inr (he.symm.trans (this ▸ (Gap.timer_final hn).2))
  · rintro (⟨i, hi, he⟩ | he)
    · rw [← Gap.timer_tick hn i hi] at he
      exact ⟨i, by omega, by omega⟩
    · exact ⟨2 * n + 1, le_rfl, (Gap.timer_final hn).2.trans he.symm⟩

theorem timerCalendar_card (hn : 3 ≤ n) :
    (timerCalendar n).card = (pairWindow n).B₀ := by
  obtain ⟨ord, bd, _⟩ := Gap.timer_assignment hn
  rw [pairWindow_budget]
  symm
  refine (card_range (2 * n + 2)).symm.trans ?_
  let t (i : ℕ) := (pairWindow n).slotOf (Gap.tick (Gap.timer n) i)
  have val (i : ℕ) (hi : i ∈ range (2 * n + 2)) : (t i).val = Gap.tick (Gap.timer n) i := by
    rw [mem_range] at hi
    exact (pairWindow n).slotOf_val (bd i (by omega))
  apply card_bij (fun i _ ↦ t i)
  · intro i hi
    rw [timer_listed]
    exact ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), (val i hi).symm⟩
  · intro i hi j hj he
    have e := congrArg Fin.val he
    rw [val i hi, val j hj] at e
    rw [mem_range] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact ((ord i j h (by omega)).ne e).elim
    · exact h
    · exact ((ord j i h (by omega)).ne e.symm).elim
  · intro a ha
    obtain ⟨i, hi, he⟩ := (timer_listed a).mp ha
    have hr : i ∈ range (2 * n + 2) := mem_range.mpr (by omega)
    exact ⟨i, hr, Fin.ext ((val i hr).trans he)⟩

/-- Singletons carry no workload mass, but still need a service certificate. -/
theorem timer_single (hn : 3 ≤ n) (a : Fin (pairWindow n).H) :
    Serves 8 {a} (timerCalendar n) := by
  obtain ⟨⟨tick, lo, bd, _⟩, hi⟩ := (Gap.timer_service hn).1 a.val a.isLt
  rw [Gap.timer_span hn] at bd
  let t : Fin (pairWindow n).H := ⟨Gap.first (Gap.timer n) a.val, bd⟩
  have ht : t ∈ timerCalendar n := (mem_timerCalendar t).mpr tick
  refine ⟨fun _ ↦ t, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun _ _ ↦ ht
  · simpa only [mem_singleton, forall_eq] using (show a ≤ t from lo)
  · simpa only [mem_singleton, forall_eq] using (show t.val ≤ a.val + 8 from hi)
  · intro i hi j hj _
    exact (mem_singleton.mp hi).trans (mem_singleton.mp hj).symm

/-- The assigned natural starts give a matching with the eight-slot deadlines. -/
theorem timer_pair_matching (hn : 3 ≤ n) {a b : Fin (pairWindow n).H} (hab : a < b) :
    ∃ f, Matching 8 {a, b} (timerCalendar n) f ∧
      (f a).val = Gap.first (Gap.timer n) a.val ∧
      (f b).val = Gap.second (Gap.timer n) a.val b.val := by
  obtain ⟨lo, lo', ne, inA, inB⟩ :=
    (Gap.timer_assignment hn).2.2.1 a.val b.val hab b.isLt
  obtain ⟨spec, hi⟩ := (Gap.timer_service hn).1 a.val a.isLt
  obtain ⟨spec', _, _, hi'⟩ := (Gap.timer_service hn).2 a.val b.val hab b.isLt
  have bd := spec.2.2.1
  have bd' := spec'.2.2.1
  rw [Gap.timer_span hn] at bd bd'
  let s : Fin (pairWindow n).H := ⟨Gap.first (Gap.timer n) a.val, bd⟩
  let t : Fin (pairWindow n).H := ⟨Gap.second (Gap.timer n) a.val b.val, bd'⟩
  have hs : s ∈ timerCalendar n := (timer_listed s).mpr inA
  have ht : t ∈ timerCalendar n := (timer_listed t).mpr inB
  have hst : s ≠ t := fun e ↦ ne (congrArg Fin.val e)
  refine ⟨fun x ↦ if x = a then s else t, ⟨?_, ?_, ?_, ?_⟩, by simp [s], by simp [hab.ne', t]⟩
  · simp [hab.ne', hs, ht]
  · simpa [hab.ne'] using (show a ≤ s ∧ b ≤ t from ⟨lo, lo'⟩)
  · simpa [hab.ne'] using (show s.val ≤ a.val + 8 ∧ t.val ≤ b.val + 8 from ⟨hi, hi'⟩)
  · simp [hab.ne', hst, hst.symm]

theorem timer_universal (hn : 3 ≤ n) (x : (pairWindow n).Active) :
    (pairWindow n).feasible x (timerCalendar n) := by
  have lower := card_pos.mpr x.property.1
  have upper : x.val.card ≤ 2 := x.property.2
  change Serves 8 x.val (timerCalendar n)
  rcases (show x.val.card = 1 ∨ x.val.card = 2 by omega) with h | h
  · obtain ⟨a, ha⟩ := card_eq_one.mp h
    rw [ha]
    exact timer_single hn a
  · obtain ⟨a, b, hab, he⟩ := (pairWindow n).pair_sorted h
    rw [he]
    obtain ⟨f, hf, _⟩ := timer_pair_matching hn hab
    exact ⟨f, hf⟩

/-- Including silence, the actual slot FIFO is valid on every input. -/
theorem timer_all_inputs (hn : 3 ≤ n) (x : (pairWindow n).Input) :
    Matching 8 ((pairWindow n).arrivals x) (timerCalendar n)
      (fifo ((pairWindow n).arrivals x) (timerCalendar n)) :=
  fifo_serves (serves_all (timer_universal hn) x)

#print axioms mem_timerCalendar
#print axioms timer_listed
#print axioms timerCalendar_formula
#print axioms timerCalendar_card
#print axioms timer_single
#print axioms timer_pair_matching
#print axioms timer_universal
#print axioms timer_all_inputs
end
end Handoff.Slots.Window

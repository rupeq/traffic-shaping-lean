import ThresholdCounting

/-! Block geometry and burst tests. The last interval may be empty. -/
namespace HandoffThreshold
open Finset
noncomputable section

structure Layout where
  n : ℕ
  D : ℕ
  m : ℕ
  h : ℕ
  pos : 0 < m
  short : h < D + m

namespace Layout
variable (L : Layout)

def period := L.D + L.m
def start (i : ℕ) := i * L.period
def width (i : ℕ) := if i < L.n then L.period else L.h
def stop (i : ℕ) := L.start i + L.width i
def demand (i : ℕ) := min L.m (L.width i)
def first (i : ℕ) := L.start i + (L.width i - L.m)
def H := L.start L.n + L.h
def B₀ := L.n * L.m + min L.m L.h
def tests := L.n + if L.h = 0 then 0 else 1

theorem period_pos : 0 < L.period := by
  unfold period
  have := L.pos
  omega

theorem start_mono {i j : ℕ} (h : i ≤ j) : L.start i ≤ L.start j :=
  Nat.mul_le_mul_right _ h

theorem start_succ (i : ℕ) : L.start (i + 1) = L.start i + L.period :=
  Nat.succ_mul _ _

theorem width_le (i : ℕ) : L.width i ≤ L.period := by
  unfold width
  split
  · exact le_rfl
  · exact L.short.le

theorem stop_le {i j : ℕ} (h : i < j) : L.stop i ≤ L.start j :=
  calc
    _ ≤ L.start i + L.period := Nat.add_le_add_left (L.width_le i) _
    _ = L.start (i + 1) := (L.start_succ i).symm
    _ ≤ _ := L.start_mono h

theorem stop_last : L.stop L.n = L.H := by simp [stop, width, H]

theorem stop_bound {i : ℕ} (hi : i ≤ L.n) : L.stop i ≤ L.H := by
  rcases hi.eq_or_lt with h|h
  · rw [h, L.stop_last]
  · exact (L.stop_le h).trans (Nat.le_add_right _ _)

theorem index_bounds {a : ℕ} (ha : a < L.H) :
    a / L.period ≤ L.n ∧ L.start (a / L.period) ≤ a ∧ a < L.stop (a / L.period) := by
  have ha' : a < L.start (L.n + 1) := by
    rw [L.start_succ]
    have h : L.h < L.period := L.short
    unfold H at ha
    omega
  have hi : a / L.period < L.n + 1 := (Nat.div_lt_iff_lt_mul L.period_pos).mpr ha'
  refine ⟨Nat.le_of_lt_succ hi, Nat.div_mul_le_self _ _, ?_⟩
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with he|hl
  · rw [he, L.stop_last]
    exact ha
  · have hb : a < L.start (a / L.period + 1) :=
      (Nat.div_lt_iff_lt_mul L.period_pos).mp (Nat.lt_succ_self _)
    rw [L.start_succ] at hb
    simpa [stop, width, hl] using hb

theorem intervals_disjoint {i j : ℕ} (h : i ≠ j) :
    Disjoint (Ico (L.start i) (L.stop i)) (Ico (L.start j) (L.stop j)) := by
  apply disjoint_left.mpr
  intro a hi hj
  obtain ⟨h1, h2⟩ := mem_Ico.mp hi
  obtain ⟨h3, h4⟩ := mem_Ico.mp hj
  rcases lt_or_gt_of_ne h with h|h
  · exact h2.not_ge ((L.stop_le h).trans h3)
  · exact h4.not_ge ((L.stop_le h).trans h1)

theorem demand_full {i : ℕ} (hi : i < L.n) : L.demand i = L.m := by
  simp [demand, width, hi, period]

theorem demand_sum_full : ∑ i ∈ range L.n, L.demand i = L.n * L.m := by
  calc
    _ = ∑ _ ∈ range L.n, L.m := sum_congr rfl fun _ hi ↦ L.demand_full (mem_range.mp hi)
    _ = _ := by simp

theorem demand_sum : ∑ i ∈ range (L.n + 1), L.demand i = L.B₀ := by
  rw [sum_range_succ, L.demand_sum_full]
  simp [demand, width, B₀]

theorem demand_tests : ∑ i ∈ range L.tests, L.demand i = L.B₀ := by
  by_cases h : L.h = 0
  · simp [tests, h, L.demand_sum_full, B₀]
  · simpa [tests, h] using L.demand_sum

theorem tests_pos (hm : L.m ≤ L.H) : 0 < L.tests := by
  have h := L.pos
  unfold tests
  by_cases hn : L.n = 0
  · simp [H, start, hn] at hm
    simp [hn, show L.h ≠ 0 by omega]
  · omega

/-- Arrival slots at the left of the block. -/
def burst (i : ℕ) (hi : i ≤ L.n) : Input L.H L.m :=
  ⟨Ico (L.start i) (L.start i + L.demand i), by
    apply mem_filter.mpr
    constructor
    · apply mem_powerset.mpr
      intro a ha
      apply mem_range.mpr
      exact lt_of_lt_of_le (mem_Ico.mp ha).2
        ((Nat.add_le_add_left (min_le_right _ _) _).trans (L.stop_bound hi))
    · simp [Nat.card_Ico, demand]⟩

theorem burst_card (i : ℕ) (hi : i ≤ L.n) : (L.burst i hi).val.card = L.demand i := by
  simp [burst, Nat.card_Ico]

theorem burst_window {i a s : ℕ} (hi : i ≤ L.n) (ha : a ∈ (L.burst i hi).val)
    (hs : s < L.H) (lo : a ≤ s) (up : s ≤ a + L.D) :
    s ∈ Ico (L.start i) (L.stop i) := by
  obtain ⟨ha1, ha2⟩ := mem_Ico.mp ha
  refine mem_Ico.mpr ⟨ha1.trans lo, ?_⟩
  rcases hi.eq_or_lt with he|hl
  · rw [he, L.stop_last]
    exact hs
  · change a < L.start i + L.demand i at ha2
    rw [L.demand_full hl] at ha2
    simp only [stop, width, if_pos hl, period]
    omega

/-- The counting argument is valid for any initial list of blocks ending by r. -/
theorem prefix_miss {N r : ℕ} (hN : N ≤ L.n + 1)
    (endBy : ∀ i < N, L.stop i ≤ r) {y : Finset ℕ} (hy : y ⊆ range L.H)
    (budget : (before y r).card < ∑ i ∈ range N, L.demand i) :
    ∃ i : Fin N, ¬ Serves L.D (L.burst i (by omega)).val y := by
  refine budget_miss _ (fun i ↦ Ico (L.start i) (L.stop i)) ?_ y (before y r) ?_ ?_
  · intro i j h
    exact L.intervals_disjoint (fun he ↦ h (Fin.ext he))
  · intro i a ha s hs hlo hhi
    have hw := L.burst_window (i := i) (by omega) ha (mem_range.mp (hy hs)) hlo hhi
    exact ⟨hw, mem_filter.mpr ⟨hs, lt_of_lt_of_le (mem_Ico.mp hw).2 (endBy i i.isLt)⟩⟩
  · simp only [burst_card, Fin.sum_univ_eq_sum_range]
    exact budget

theorem tests_le : L.tests ≤ L.n + 1 := by unfold tests; split <;> omega

theorem offline_miss {y : Finset ℕ} (hy : y ⊆ range L.H) (budget : y.card < L.B₀) :
    ∃ i : Fin L.tests, ¬ Serves L.D (L.burst i (by have := L.tests_le; omega)).val y := by
  apply L.prefix_miss (r := L.H) L.tests_le (fun i hi ↦ L.stop_bound
    (by have := L.tests_le; omega)) hy
  rw [L.demand_tests]
  exact lt_of_le_of_lt (card_filter_le _ _) budget

theorem causal_miss (hh : L.m ≤ L.h) {y : Finset ℕ} (hy : y ⊆ range L.H)
    (budget : (before y (L.H - L.m)).card + L.m < L.B₀) :
    ∃ i : Fin L.n, ¬ Serves L.D (L.burst i i.isLt.le).val y := by
  refine L.prefix_miss (r := L.H - L.m) (Nat.le_succ _) ?_ hy ?_
  · intro i hi
    have := L.stop_le hi
    unfold H
    omega
  · rw [L.demand_sum_full]
    unfold B₀ at budget
    omega

end Layout
end
end HandoffThreshold

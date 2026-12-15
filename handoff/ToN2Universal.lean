import ToN2Window

/-! A universal calendar of exactly the sum of the block quotas. -/
namespace Handoff.Slots.Window
open Finset
noncomputable section
variable (w : Window)

def tailStart (i : w.Block) := w.stop i - w.k i

def U : w.Calendar := univ.filter fun a ↦ w.tailStart (w.bin a) ≤ a.val

theorem tail_bounds (i : w.Block) :
    w.start i ≤ w.tailStart i ∧ w.tailStart i ≤ w.start i + w.D ∧
    w.tailStart i + w.k i = w.stop i := by
  have := w.k_bounds i
  unfold tailStart
  omega

theorem U_count (i : w.Block) : w.N i w.U = w.k i := by
  have h := w.tail_bounds i
  have he : w.U.filter (fun a ↦ w.bin a = i) = w.slice (w.tailStart i) (w.k i) := by
    ext a
    simp only [U, mem_filter, mem_univ, true_and, in_slice]
    constructor
    · rintro ⟨hl, he⟩
      rw [he] at hl
      rw [h.2.2]
      exact ⟨hl, ((w.bin_eq a i).mp he).2⟩
    · rintro ⟨hl, hr⟩
      rw [h.2.2] at hr
      have he := (w.bin_eq a i).mpr ⟨h.1.trans hl, hr⟩
      exact ⟨by rwa [he], he⟩
  unfold N
  rw [he]
  exact w.card_slice _ _ (by rw [h.2.2]; exact (w.k_bounds i).2.2.2)

theorem U_card : w.U.card = w.B₀ := by
  rw [← w.partition, ← w.quota_sum]
  exact sum_congr rfl fun i _ ↦ w.U_count i

/-- Number of reports in this block strictly preceding the current arrival. -/
def earlier (x : w.Calendar) (i : w.Block) (a : Fin w.H) :=
  x.filter fun b ↦ w.start i ≤ b.val ∧ b < a

theorem earlier_bounds (x : w.Active) {a : Fin w.H} (ha : a ∈ x.val) (i : w.Block)
    :
    (w.earlier x.val i a).card < w.m ∧
    (w.earlier x.val i a).card ≤ a.val - w.start i := by
  constructor
  · have h : w.earlier x.val i a ⊂ x.val := by
      refine ⟨filter_subset _ _, fun hs ↦ ?_⟩
      exact (lt_irrefl a) (mem_filter.mp (hs ha)).2.2
    exact (card_lt_card h).trans_le x.property.2
  · refine le_trans ?_ (card_range (a.val - w.start i)).le
    apply card_le_card_of_injOn (fun b ↦ b.val - w.start i)
    · intro b hb
      have := (mem_filter.mp hb).2
      exact mem_range.mpr (show b.val - w.start i < a.val - w.start i by omega)
    · intro b hb c hc e
      have := (mem_filter.mp hb).2
      have := (mem_filter.mp hc).2
      change b.val - w.start i = c.val - w.start i at e
      omega

/-- The later of arrival and the tick of the same rank in the block tail. -/
def stamp (x : w.Active) (i : w.Block) (a : Fin w.H) :=
  max a.val (w.tailStart i + (w.earlier x.val i a).card)

theorem stamp_bounds (x : w.Active) {a : Fin w.H} (ha : a ∈ x.val)
    (i : w.Block) (hi : w.bin a = i) :
    w.tailStart i ≤ w.stamp x i a ∧ w.stamp x i a < w.stop i ∧
    a.val ≤ w.stamp x i a ∧ w.stamp x i a ≤ a.val + w.D := by
  have he := w.earlier_bounds x ha i
  have ha' := (w.bin_eq a i).mp hi
  have ht := w.tail_bounds i
  have he' : (w.earlier x.val i a).card < w.k i := by unfold k; omega
  unfold stamp
  omega

theorem stamp_strict (x : w.Active) {a b : Fin w.H} (ha : a ∈ x.val) (hab : a < b)
    (i : w.Block) (hi : w.bin a = i) : w.stamp x i a < w.stamp x i b := by
  have sub : w.earlier x.val i a ⊂ w.earlier x.val i b := by
    constructor
    · intro c hc
      obtain ⟨hc', hl, hr⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨hc', hl, hr.trans hab⟩
    · intro h
      have hm : a ∈ w.earlier x.val i b :=
        mem_filter.mpr ⟨ha, ((w.bin_eq a i).mp hi).1, hab⟩
      exact (lt_irrefl a) (mem_filter.mp (h hm)).2.2
  have := card_lt_card sub
  unfold stamp
  omega

def assign (x : w.Active) (a : Fin w.H) : Fin w.H :=
  if ha : a ∈ x.val then
    ⟨w.stamp x (w.bin a) a, (w.stamp_bounds x ha _ rfl).2.1.trans_le
      (w.k_bounds _).2.2.2⟩
  else a

theorem assign_val (x : w.Active) {a : Fin w.H} (ha : a ∈ x.val) :
    (w.assign x a).val = w.stamp x (w.bin a) a := by simp [assign, ha]

theorem assign_bin (x : w.Active) {a : Fin w.H} (ha : a ∈ x.val) :
    w.bin (w.assign x a) = w.bin a := by
  rw [w.bin_eq, w.assign_val x ha]
  have h := w.stamp_bounds x ha _ rfl
  exact ⟨(w.tail_bounds _).1.trans h.1, h.2.1⟩

theorem U_serves (x : w.Active) : w.feasible x w.U := by
  refine ⟨w.assign x, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro a ha
    simp only [U, mem_filter, mem_univ, true_and, w.assign_bin x ha, w.assign_val x ha]
    exact (w.stamp_bounds x ha _ rfl).1
  · intro a ha
    change a.val ≤ (w.assign x a).val
    rw [w.assign_val x ha]
    exact (w.stamp_bounds x ha _ rfl).2.2.1
  · intro a ha
    rw [w.assign_val x ha]
    exact (w.stamp_bounds x ha _ rfl).2.2.2
  · intro a ha b hb eq
    have same := congrArg w.bin eq
    rw [w.assign_bin x ha, w.assign_bin x hb] at same
    have e := congrArg Fin.val eq
    rw [w.assign_val x ha, w.assign_val x hb, ← same] at e
    rcases lt_trichotomy a b with h | h | h
    · exact ((w.stamp_strict x ha h _ rfl).ne e).elim
    · exact h
    · exact ((w.stamp_strict x hb h _ same.symm).ne e.symm).elim

theorem exists_calendar : ∃ y, w.size y = w.B₀ ∧ ∀ x, w.feasible x y :=
  ⟨w.U, by simp [size, w.U_card], w.U_serves⟩

#print axioms exists_calendar
end
end Handoff.Slots.Window

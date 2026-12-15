import Common
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Field.Basic

/-! Earliest eligible service for a given finite calendar. -/
namespace Handoff.Slots
open Finset
noncomputable section

abbrev Trace (H : ℕ) := Finset (Fin H)
abbrev Assignment (H : ℕ) := Fin H → Fin H

variable {H D : ℕ} {x y : Trace H} {f : Assignment H}

/-- Starts lie in the window by type. The upper bound thus includes the terminal cutoff. -/
structure Matching (D : ℕ) (x y : Trace H) (f : Assignment H) : Prop where
  tick : ∀ a ∈ x, f a ∈ y
  after : ∀ a ∈ x, a ≤ f a
  deadline : ∀ a ∈ x, (f a).val ≤ a.val + D
  distinct : ∀ a ∈ x, ∀ b ∈ x, f a = f b → a = b

def Serves (D : ℕ) (x y : Trace H) : Prop := ∃ f, Matching D x y f

theorem immediate (D : ℕ) (x : Trace H) : Matching D x x id :=
  ⟨fun _ h ↦ h, fun _ _ ↦ le_rfl, fun _ _ ↦ Nat.le_add_right _ _, fun _ _ _ _ h ↦ h⟩

theorem Matching.count (h : Matching D x y f) : x.card ≤ y.card :=
  card_le_card_of_injOn f (fun a ha ↦ h.tick a ha)
    (fun a ha b hb ↦ h.distinct a ha b hb)

/-- Default value on failure is irrelevant on feasible inputs. -/
def first (y : Trace H) (a : Fin H) : Fin H :=
  if h : (y.filter (a ≤ ·)).Nonempty then (y.filter (a ≤ ·)).min' h else a

theorem first_spec (h : Matching D x y f) {a : Fin H} (ha : a ∈ x) :
    first y a ∈ y ∧ a ≤ first y a ∧ first y a ≤ f a := by
  have ht : f a ∈ y.filter (a ≤ ·) := mem_filter.mpr ⟨h.tick a ha, h.after a ha⟩
  have hn : (y.filter (a ≤ ·)).Nonempty := ⟨f a, ht⟩
  rw [first, dif_pos hn]
  exact ⟨(mem_filter.mp (min'_mem _ hn)).1, (mem_filter.mp (min'_mem _ hn)).2,
    min'_le _ _ ht⟩

/-- Process arrivals in increasing order and remove each assigned tick. -/
def fifo (x y : Trace H) : Assignment H :=
  if h : x.Nonempty then
    let a := x.min' h
    let s := first y a
    fun b ↦ if b = a then s else fifo (x.erase a) (y.erase s) b
  else id
termination_by x.card
decreasing_by exact card_erase_lt_of_mem (min'_mem _ _)

def delay (x : Trace H) (f : Assignment H) : ℕ := ∑ a ∈ x, ((f a).val - a.val)
def avgDelay (x : Trace H) (f : Assignment H) : ℝ := (delay x f : ℝ) / x.card

theorem avg_nonneg (x : Trace H) (f : Assignment H) : 0 ≤ avgDelay x f :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem delay_split (f : Assignment H) {a : Fin H} (ha : a ∈ x) :
    delay x f = ((f a).val - a.val) + delay (x.erase a) f :=
  (add_sum_erase _ (fun b ↦ (f b).val - b.val) ha).symm

/-- If another report used the chosen first tick, move it to the vacated start. -/
private theorem exchange (h : Matching D x y f) (a s : Fin H)
    (ha : a ∈ x) (hmin : ∀ b ∈ x, a ≤ b) (hsa : a ≤ s) (hs : s ≤ f a) :
    ∃ g, Matching D (x.erase a) (y.erase s) g ∧
      (s.val - a.val) + delay (x.erase a) g ≤ delay x f := by
  let g : Assignment H := fun b ↦ if f b = s then f a else f b
  have ne : ∀ b ∈ x.erase a, f b ≠ f a := by
    intro b hb he
    obtain ⟨hn, hm⟩ := mem_erase.mp hb
    exact hn (h.distinct b hm a ha he)
  refine ⟨g, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro b hb
    have hm := (mem_erase.mp hb).2
    unfold g
    split
    · exact mem_erase.mpr ⟨fun e ↦ ne b hb (by exact ‹f b = s›.trans e.symm), h.tick a ha⟩
    · exact mem_erase.mpr ⟨‹_›, h.tick b hm⟩
  · intro b hb
    have hl := h.after b (mem_erase.mp hb).2
    unfold g
    split
    · exact hl.trans (by rwa [‹f b = s›])
    · exact hl
  · intro b hb
    have hm := (mem_erase.mp hb).2
    unfold g
    split
    · exact (h.deadline a ha).trans (Nat.add_le_add_right (hmin b hm) D)
    · exact h.deadline b hm
  · intro b hb c hc he
    apply h.distinct b (mem_erase.mp hb).2 c (mem_erase.mp hc).2
    unfold g at he
    split at he <;> split at he
    · exact ‹f b = s›.trans ‹f c = s›.symm
    · exact (ne c hc he.symm).elim
    · exact (ne b hb he).elim
    · exact he
  · obtain ⟨c, hc⟩ : ∃ c, ∀ b ∈ x.erase a, f b = s → b = c := by
      by_cases he : ∃ b ∈ x.erase a, f b = s
      · obtain ⟨c, hc, heq⟩ := he
        exact ⟨c, fun b hb e ↦ h.distinct b (mem_erase.mp hb).2 c (mem_erase.mp hc).2
          (e.trans heq.symm)⟩
      · exact ⟨a, fun b hb e ↦ (he ⟨b, hb, e⟩).elim⟩
    have bound : delay (x.erase a) g ≤ delay (x.erase a) f + ((f a).val - s.val) := by
      calc
        _ ≤ ∑ b ∈ x.erase a, (((f b).val - b.val) +
              if b = c then (f a).val - s.val else 0) := by
          apply sum_le_sum
          intro b hb
          unfold g
          split
          · rename_i e
            have hl := h.after b (mem_erase.mp hb).2
            rw [if_pos (hc b hb e), e]
            omega
          · exact Nat.le_add_right _ _
        _ ≤ _ := by
          rw [sum_add_distrib, sum_ite_eq']
          unfold delay
          split <;> omega
    rw [delay_split f ha]
    omega

private theorem fifo_step (hx : x.Nonempty) (y : Trace H) :
    fifo x y = fun b ↦ if b = x.min' hx then first y (x.min' hx)
      else fifo (x.erase (x.min' hx)) (y.erase (first y (x.min' hx))) b := by
  rw [fifo, dif_pos hx]

/-- FIFO is feasible whenever there is a matching, and minimizes the total delay. -/
theorem fifo_optimal (h : Matching D x y f) :
    Matching D x y (fifo x y) ∧ delay x (fifo x y) ≤ delay x f := by
  induction x using Finset.strongInductionOn generalizing y f with
  | _ x ih =>
    by_cases hx : x.Nonempty
    · let a := x.min' hx
      let s := first y a
      let g := fifo (x.erase a) (y.erase s)
      have ha : a ∈ x := min'_mem _ _
      obtain ⟨ht, hl, hr⟩ := first_spec h ha
      obtain ⟨f', hm, hd⟩ := exchange h a s ha (fun _ hb ↦ min'_le _ _ hb) hl hr
      obtain ⟨hg, hg'⟩ := ih _ (erase_ssubset ha) hm
      have step : fifo x y = fun b ↦ if b = a then s else g b := fifo_step hx y
      have off : ∀ b ∈ x.erase a, g b ≠ s := fun b hb ↦ (mem_erase.mp (hg.tick b hb)).1
      rw [step]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro b hb
        split
        · exact ht
        · exact (mem_erase.mp (hg.tick b (mem_erase.mpr ⟨‹_›, hb⟩))).2
      · intro b hb
        split
        · subst b; exact hl
        · exact hg.after b (mem_erase.mpr ⟨‹_›, hb⟩)
      · intro b hb
        split
        · subst b; exact le_trans (show s.val ≤ (f a).val from hr) (h.deadline a ha)
        · exact hg.deadline b (mem_erase.mpr ⟨‹_›, hb⟩)
      · intro b hb c hc e
        split at e <;> split at e
        · exact ‹b = a›.trans ‹c = a›.symm
        · exact (off c (mem_erase.mpr ⟨‹_›, hc⟩) e.symm).elim
        · exact (off b (mem_erase.mpr ⟨‹_›, hb⟩) e).elim
        · exact hg.distinct b (mem_erase.mpr ⟨‹_›, hb⟩) c (mem_erase.mpr ⟨‹_›, hc⟩) e
      · rw [delay_split _ ha, if_pos rfl]
        apply le_trans _ hd
        apply Nat.add_le_add_left
        apply le_trans _ hg'
        exact le_of_eq (sum_congr rfl fun b hb ↦ by simp [(mem_erase.mp hb).1, g])
    · rw [not_nonempty_iff_eq_empty.mp hx] at *
      exact ⟨⟨by simp, by simp, by simp, by simp⟩, by simp [delay]⟩

theorem fifo_serves (h : Serves D x y) : Matching D x y (fifo x y) := by
  obtain ⟨f, hf⟩ := h
  exact (fifo_optimal hf).1

def wait (x y : Trace H) : ℝ := avgDelay x (fifo x y)

theorem wait_le (h : Matching D x y f) : wait x y ≤ avgDelay x f :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (fifo_optimal h).2) (Nat.cast_nonneg _)

@[simp] theorem wait_immediate (x : Trace H) : wait x x = 0 := by
  apply le_antisymm _ (avg_nonneg _ _)
  exact (wait_le (immediate 0 x)).trans (by simp [avgDelay, delay])

theorem fifo_immediate (x : Trace H) (a : Fin H) (ha : a ∈ x) : fifo x x a = a := by
  obtain ⟨hm, hd⟩ := fifo_optimal (immediate 0 x)
  exact le_antisymm (show (fifo x x a).val ≤ a.val by simpa using hm.deadline a ha)
    (hm.after a ha)

/-- History includes the observation at the current slot. -/
def history (t : Fin H) (x : Trace H) : Trace H := x.filter (· ≤ t)

theorem history_iff {t : Fin H} {x x' : Trace H} :
    history t x = history t x' ↔ ∀ b ≤ t, b ∈ x ↔ b ∈ x' := by
  constructor
  · intro eq b hb
    have e : b ∈ history t x ↔ b ∈ history t x' := by rw [eq]
    simpa [history, hb] using e
  · intro e
    ext b
    by_cases h : b ≤ t
    · simp [history, h, e b h]
    · simp [history, h]

/-- With the calendar fixed in advance, the assignment for every report already
seen is determined by the arrival prefix. This includes its future service slot. -/
theorem fifo_history {x x' : Trace H} {t : Fin H} (eq : history t x = history t x')
    (y : Trace H) (b : Fin H) (hb : b ∈ x) (hbt : b ≤ t) : fifo x y b = fifo x' y b := by
  induction x using Finset.strongInductionOn generalizing x' y with
  | _ x ih =>
    have he := history_iff.mp eq
    have hb' := (he b hbt).mp hb
    have hx : x.Nonempty := ⟨b, hb⟩
    have hx' : x'.Nonempty := ⟨b, hb'⟩
    have ha : x.min' hx = x'.min' hx' := by
      have l : x.min' hx ≤ t := (min'_le _ b hb).trans hbt
      have r : x'.min' hx' ≤ t := (min'_le _ b hb').trans hbt
      exact le_antisymm (min'_le _ _ ((he _ r).mpr (min'_mem _ _)))
        (min'_le _ _ ((he _ l).mp (min'_mem _ _)))
    rw [fifo_step hx, fifo_step hx', ← ha]
    by_cases h : b = x.min' hx
    · simp [h]
    simp only [if_neg h]
    refine ih _ (erase_ssubset (min'_mem _ _)) ?_ _ (mem_erase.mpr ⟨h, hb⟩)
    rw [history_iff]
    intro c hc
    simp [he c hc]

#print axioms fifo_optimal
#print axioms fifo_history
#print axioms wait_immediate

end
end Handoff.Slots

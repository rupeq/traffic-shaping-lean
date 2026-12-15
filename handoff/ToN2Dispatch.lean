import ToN2Minimum

/-! Slot actions of the greedy matching, including the distinction between data and padding. -/
namespace Handoff.Slots
open Finset
noncomputable section

variable {H D : ℕ} {x y : Trace H} {f : Assignment H}

/-- The first coordinate records a start. Its payload is empty for a dummy. -/
def action (x y : Trace H) (f : Assignment H) (t : Fin H) : Bool × Trace H :=
  (decide (t ∈ y), x.filter fun a ↦ f a = t)

theorem Matching.payload (h : Matching D x y f) {t a : Fin H}
    (ha : a ∈ (action x y f t).2) :
    (action x y f t) = (true, {a}) ∧ a ≤ t ∧ t.val ≤ a.val + D := by
  obtain ⟨hm, he⟩ := mem_filter.mp ha
  subst t
  refine ⟨?_, h.after a hm, h.deadline a hm⟩
  apply Prod.ext
  · exact decide_eq_true (h.tick a hm)
  · ext b
    change b ∈ x.filter (fun c ↦ f c = f a) ↔ b ∈ ({a} : Trace H)
    rw [mem_filter, mem_singleton]
    exact ⟨fun hb ↦ h.distinct b hb.1 a hm hb.2, by rintro rfl; exact ⟨hm, rfl⟩⟩

/-- At a tick, any pending report forces service of itself or an earlier report.
This property does not require the auxiliary matching used in the FIFO exchange proof. -/
theorem fifo_pending {t : Fin H} (ht : t ∈ y) (b : Fin H) (hb : b ∈ x)
    (arrived : b ≤ t) (pending : t ≤ fifo x y b) :
    ∃ a ∈ x, a ≤ b ∧ fifo x y a = t := by
  induction x using Finset.strongInductionOn generalizing y with
  | _ x ih =>
    have hx : x.Nonempty := ⟨b, hb⟩
    let a := x.min' hx
    let z := first y a
    have ha : a ∈ x := min'_mem _ _
    have hab : a ≤ b := min'_le _ _ hb
    have hz : z ≤ t := by
      have hm : t ∈ y.filter (a ≤ ·) := mem_filter.mpr ⟨ht, hab.trans arrived⟩
      have hn : (y.filter (a ≤ ·)).Nonempty := ⟨t, hm⟩
      rw [show z = first y a from rfl, first, dif_pos hn]
      exact min'_le _ _ hm
    have step (c) : fifo x y c = if c = a then z else fifo (x.erase a) (y.erase z) c := by
      rw [fifo, dif_pos hx]
    by_cases he : t = z
    · exact ⟨a, ha, hab, by rw [step, if_pos rfl, he]⟩
    have hba : b ≠ a := by
      intro e
      rw [step, if_pos e] at pending
      exact he (le_antisymm pending hz)
    rw [step, if_neg hba] at pending
    obtain ⟨c, hc, hcb, heq⟩ := ih _ (erase_ssubset ha) (mem_erase.mpr ⟨he, ht⟩)
      (mem_erase.mpr ⟨hba, hb⟩) pending
    exact ⟨c, (mem_erase.mp hc).2, hcb, by rw [step, if_neg (mem_erase.mp hc).1, heq]⟩

/-- On a feasible calendar a tick is padded exactly when the queue is empty.
If there is a report, the payload is the oldest pending one. -/
theorem fifo_dispatch (hs : Serves D x y) {t : Fin H} (ht : t ∈ y) :
    ((action x y (fifo x y) t = (true, ∅)) ∧
        ∀ b ∈ x, b ≤ t → fifo x y b < t) ∨
    (∃ a ∈ x, action x y (fifo x y) t = (true, {a}) ∧ a ≤ t ∧ fifo x y a = t ∧
        ∀ b ∈ x, b ≤ t → t ≤ fifo x y b → a ≤ b) := by
  have hm := fifo_serves hs
  by_cases e : ∃ a ∈ x, fifo x y a = t
  · obtain ⟨a, ha, eq⟩ := e
    have payload : a ∈ (action x y (fifo x y) t).2 := mem_filter.mpr ⟨ha, eq⟩
    obtain ⟨act, hle, _⟩ := hm.payload payload
    refine Or.inr ⟨a, ha, act, hle, eq, ?_⟩
    intro b hb hbt hpend
    obtain ⟨c, hc, hcb, he⟩ := fifo_pending ht b hb hbt hpend
    exact (hm.distinct a ha c hc (eq.trans he.symm)).le.trans hcb
  · left
    constructor
    · apply Prod.ext
      · exact decide_eq_true ht
      · ext a
        simp [action]
        exact fun ha eq ↦ e ⟨a, ha, eq⟩
    · intro b hb hbt
      by_contra! hpend
      obtain ⟨a, ha, _, he⟩ := fifo_pending ht b hb hbt hpend
      exact e ⟨a, ha, he⟩

/-- The current action on a predetermined calendar can be evaluated on the prefix alone. -/
theorem action_fixed (hs : Serves D x y) (t : Fin H) :
    action x y (fifo x y) t = action (history t x) y (fifo (history t x) y) t := by
  have eq : history t x = history t (history t x) := by ext a; simp [history]
  refine Prod.ext ?_ ?_
  · rfl
  ext a
  change (a ∈ x.filter (fun b ↦ fifo x y b = t)) ↔
    a ∈ (history t x).filter (fun b ↦ fifo (history t x) y b = t)
  rw [mem_filter, mem_filter]
  constructor
  · rintro ⟨ha, he⟩
    have hl := (fifo_serves hs).after a ha
    rw [he] at hl
    exact ⟨mem_filter.mpr ⟨ha, hl⟩, (fifo_history eq y a ha hl).symm.trans he⟩
  · rintro ⟨hh, he⟩
    obtain ⟨ha, hl⟩ := mem_filter.mp hh
    exact ⟨ha, (fifo_history eq y a ha hl).trans he⟩

theorem action_immediate (x : Trace H) (t : Fin H) :
    action x x (fifo x x) t =
      action (history t x) (history t x) (fifo (history t x) (history t x)) t := by
  apply Prod.ext
  · simp [action, history]
  · ext a
    change (a ∈ x.filter (fun b ↦ fifo x x b = t)) ↔
      a ∈ (history t x).filter (fun b ↦ fifo (history t x) (history t x) b = t)
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨ha, he⟩
      rw [fifo_immediate x a ha] at he
      have hh : a ∈ history t x := mem_filter.mpr ⟨ha, he.le⟩
      exact ⟨hh, (fifo_immediate _ a hh).trans he⟩
    · rintro ⟨hh, he⟩
      have ha := (mem_filter.mp hh).1
      rw [fifo_immediate _ a hh] at he
      exact ⟨ha, (fifo_immediate x a ha).trans he⟩

#print axioms Matching.payload
#print axioms fifo_dispatch
#print axioms action_fixed
#print axioms action_immediate
end
end Handoff.Slots

import ToN2Dispatch

/-! A private draw made before arrivals, followed by deterministic slot decisions. -/
namespace Handoff.Slots.Window
open Finset
noncomputable section

variable (w : Window)

/-- A finite private seed has one law for every input. Both starts and payloads
must be produced by the same function of the seed, slot and current input history. -/
structure Online (s : w.Sender) (R : Type) [Fintype R] where
  chance : R → ℝ
  nonneg : ∀ r, 0 ≤ chance r
  prob : ∑ r, chance r = 1
  ticks : R → w.Input → w.Calendar
  assign : R → w.Input → Assignment w.H
  joint : ∀ x y f, s x y f =
    ∑ r, if y = ticks r x ∧ f = assign r x then chance r else 0
  step : R → Fin w.H → w.Calendar → Bool × w.Calendar
  online : ∀ r x t, action (w.arrivals x) (ticks r x) (assign r x) t =
    step r t (history t (w.arrivals x))

def Causal (s : w.Sender) : Prop :=
  ∃ (R : Type) (_ : Fintype R), Nonempty (w.Online s R)

/-- Probability that the observed prefix equals a given calendar through slot t. -/
def prefixMass (s : w.Sender) (x : w.Input) (t : Fin w.H) (a : w.Calendar) : ℝ :=
  mean (w.law s x) (fun y ↦ if history t y = a then 1 else 0)

def PrefixCausal (s : w.Sender) : Prop :=
  ∀ t x z, history t (w.arrivals x) = history t (w.arrivals z) →
    ∀ a, w.prefixMass s x t a = w.prefixMass s z t a

variable {w} {s : w.Sender} {R : Type} [Fintype R] (p : w.Online s R)

/-- Each draw agrees on every earlier action when the input prefixes agree. -/
theorem Online.same_action (r : R) {x z : w.Input} {t : Fin w.H}
    (eq : history t (w.arrivals x) = history t (w.arrivals z)) (b : Fin w.H) (hb : b ≤ t) :
    action (w.arrivals x) (p.ticks r x) (p.assign r x) b =
      action (w.arrivals z) (p.ticks r z) (p.assign r z) b := by
  have he : history b (w.arrivals x) = history b (w.arrivals z) :=
    history_iff.mpr fun a ha ↦ history_iff.mp eq a (ha.trans hb)
  rw [p.online, p.online, he]

theorem Online.same_ticks (r : R) {x z : w.Input} {t : Fin w.H}
    (eq : history t (w.arrivals x) = history t (w.arrivals z)) :
    history t (p.ticks r x) = history t (p.ticks r z) := by
  apply history_iff.mpr
  intro b hb
  have h := congrArg Prod.fst (p.same_action r eq b hb)
  simpa [action] using h

theorem Online.marginal (x : w.Input) (y : w.Calendar) :
    w.law s x y = ∑ r, if y = p.ticks r x then p.chance r else 0 := by
  unfold law
  simp_rw [p.joint]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  by_cases e : y = p.ticks r x <;> simp [e]

theorem Online.prefixMass_eq (x : w.Input) (t : Fin w.H) (a : w.Calendar) :
    w.prefixMass s x t a = ∑ r, if history t (p.ticks r x) = a then p.chance r else 0 := by
  unfold prefixMass mean
  simp_rw [p.marginal, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_eq_single (p.ticks r x)]
  · simp
  · intro y _ hne
    simp [hne]
  · simp

/-- Every realization by such decisions has identical observable prefix laws. -/
theorem Causal.prefix {s : w.Sender} (h : w.Causal s) : w.PrefixCausal s := by
  obtain ⟨R, inst, ⟨p⟩⟩ := h
  intro t x z eq a
  rw [p.prefixMass_eq, p.prefixMass_eq]
  exact sum_congr rfl fun r _ ↦ by rw [p.same_ticks r eq]

#print axioms Online.same_action
#print axioms Causal.prefix
end
end Handoff.Slots.Window

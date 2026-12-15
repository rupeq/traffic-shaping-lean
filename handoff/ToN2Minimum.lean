import ToN2JointLaw

/-! Necessity in the finite slot model. No condition on the sender's history is needed. -/
namespace Handoff.Slots.Window
open Finset
noncomputable section

variable {w : Window} {s : w.Sender} {B : ℕ} {δ : ℝ} {π : w.Workload} {u : w.Calendar}

theorem serves_all (hu : ∀ x, w.feasible x u) (x : w.Input) :
    Serves w.D (w.arrivals x) u := by
  cases x with
  | none => exact ⟨id, by constructor <;> simp [arrivals]⟩
  | some a => exact hu a

theorem Valid.service (h : w.Valid s B δ) (x : w.Active) (y : w.Calendar)
    (hy : 0 < w.P s x y) : w.feasible x y :=
  (h.law_support (some x) y hy).2

theorem Valid.tv_formula (h : w.Valid s B δ) (x z : w.Input) :
    tv (w.law s x) (w.law s z) = (∑ y, |w.law s x y - w.law s z y|) / 2 :=
  tv_half_sum (h.prob x) (h.prob z)

theorem Valid.idle_lower (h : w.Valid s B δ) :
    (1 - δ) * w.B₀ ≤ w.T s 0 := by
  rw [T_zero]
  exact (w.tests.idle (h.law_nonneg none) (h.prob none) h.privateTV h.service).1

theorem Valid.quotas (h : w.Valid s B δ) (eq : w.T s 0 = (1 - δ) * w.B₀)
    (y : w.Calendar) (hy : 0 < w.Q s y) (hn : y ≠ ∅) (i : w.Block) :
    w.N i y = w.k i := by
  rw [T_zero] at eq
  exact ((w.tests.idle (h.law_nonneg none) (h.prob none) h.privateTV h.service).2 eq).2.1
    y hy hn i

/-- Instantiate the abstract equality proof with the slot tests and the FIFO objective. -/
theorem Valid.equality_bounds (h : w.Valid s B δ) (best : w.Best π u)
    (eq : w.T s 0 = (1 - δ) * w.B₀) :
    EqualityBounds (w.P s) (w.Q s) w.size ∅ w.feasible w.j π.weight
      (fun x y ↦ wait x.val y) δ w.B₀ (w.score π u) := by
  rw [T_zero] at eq
  have pos : ∀ x, 0 < w.j x := fun x ↦ Nat.cast_pos.mpr (card_pos.mpr x.property.1)
  have count : ∀ x y, w.feasible x y → w.j x ≤ w.size y := by
    rintro x y ⟨f, hf⟩
    exact Nat.cast_le.mpr hf.count
  exact (w.tests.necessity (h.law_nonneg none) (h.prob none)
    (fun x ↦ h.law_nonneg (some x)) (fun x ↦ h.prob (some x)) h.privateTV h.service
    pos count π.nonneg (wait := fun x y ↦ wait x.val y)
    (fun _ _ ↦ avg_nonneg _ _) best.least).2 eq

variable (w) in
/-- Conclusions about the observable rows, including the silent row. -/
structure CommonPart (s : w.Sender) (δ : ℝ) : Prop where
  empty : w.Q s ∅ = δ
  minimum : ∀ y, IsLeast (Set.range fun x ↦ w.law s x y) (core (w.Q s) ∅ y)
  mass : ∑ y, core (w.Q s) ∅ y = 1 - δ
  universal : ∀ y, 0 < core (w.Q s) ∅ y → y.card = w.B₀ ∧
    ∀ x, Matching w.D (w.arrivals x) y (fifo (w.arrivals x) y)
  exactTV : ∀ x, tv (w.P s x) (w.Q s) = δ
  pairTV : ∀ x z, tv (w.P s x) (w.P s z) ≤ δ

variable (w) in
/-- The comparison is with actual joint costs, even for randomized, non-FIFO service. -/
structure AtMinimum (s : w.Sender) (π : w.Workload) (δ opt : ℝ) : Prop where
  common : w.CommonPart s δ
  pointwise : ∀ x, (1 - δ) * w.B₀ + (w.arrivals x).card * δ ≤ w.tx s x
  bySize : ∀ r ≤ w.m, (1 - δ) * w.B₀ + (r : ℝ) * δ ≤ w.T s r
  waiting : (1 - δ) * opt ≤ w.W s π

theorem Valid.at_minimum (h : w.Valid s B δ) (best : w.Best π u)
    (eq : w.T s 0 = (1 - δ) * w.B₀) : w.AtMinimum s π δ (w.score π u) := by
  have e := h.equality_bounds best eq
  have pt : ∀ x, (1 - δ) * w.B₀ + (w.arrivals x).card * δ ≤ w.tx s x := by
    intro x
    cases x with
    | none =>
      rw [T_zero] at eq
      simpa [tx, arrivals, Q] using eq.ge
    | some a => exact e.transmissions a
  refine ⟨⟨e.empty, ?_, e.mass, ?_, e.exactTV, e.pairTV⟩, pt, fun r hr ↦ w.T_bound hr pt,
    e.workload.trans (h.fifo_lower π)⟩
  · intro y
    have rows : (fun x ↦ w.law s x y) = (fun x ↦ row (w.P s) (w.Q s) x y) := by
      funext x
      cases x <;> rfl
    rw [rows]
    exact e.common y
  · intro y hy
    obtain ⟨sz, hu⟩ := e.universal y hy
    exact ⟨Nat.cast_inj.mp sz, fun x ↦ fifo_serves (serves_all hu x)⟩

#print axioms Valid.tv_formula
#print axioms Valid.idle_lower
#print axioms Valid.quotas
#print axioms Valid.at_minimum
end
end Handoff.Slots.Window

import ToN2Online

/-! Theorem 2. One minimizing FIFO calendar and immediate service attain all
the bounds simultaneously. A single input-independent draw implements the joint law. -/
namespace Handoff.Slots.Window
open Finset
noncomputable section

variable (w : Window)

/-- Conditional on the public calendar, use the greedy assignment.
Both terms in the mixture count when the two calendars happen to coincide. -/
def blend (δ : ℝ) (u : w.Calendar) : w.Sender := fun x y f ↦
  if f = fifo (w.arrivals x) y then mix δ u (w.arrivals x) y else 0

def branch (u : w.Calendar) (r : Fin 2) (a : w.Calendar) : w.Calendar :=
  if r = 0 then u else a

theorem blend_law (δ : ℝ) (u : w.Calendar) (x : w.Input) :
    w.law (w.blend δ u) x = mix δ u (w.arrivals x) := by
  funext y
  simp [law, blend]

theorem arrivals_bound (x : w.Input) : (w.arrivals x).card ≤ w.m := by
  cases x with
  | none => simp [arrivals]
  | some a => exact a.property.2

/-- The uniform averages over inputs count every admissible set of arrival slots once. -/
theorem arrivals_bijective :
    Function.Bijective (fun x : w.Input ↦
      (⟨w.arrivals x, w.arrivals_bound x⟩ : {a : w.Calendar // a.card ≤ w.m})) := by
  constructor
  · intro x z h
    have eq : w.arrivals x = w.arrivals z := congrArg Subtype.val h
    cases x with
    | none =>
      cases z with
      | none => rfl
      | some b => exact (b.property.1.ne_empty eq.symm).elim
    | some a =>
      cases z with
      | none => exact (a.property.1.ne_empty eq).elim
      | some b => exact congrArg some (Subtype.ext eq)
  · rintro ⟨a, ha⟩
    by_cases h : a.Nonempty
    · exact ⟨some ⟨a, h, ha⟩, rfl⟩
    · exact ⟨none, Subtype.ext (not_nonempty_iff_eq_empty.mp h).symm⟩

variable {w} {δ : ℝ} {u : w.Calendar} {π : w.Workload} {B : ℕ}

theorem Best.branch_ok (hu : w.Best π u) (cap : w.B₀ ≤ B) (r : Fin 2) (x : w.Input) :
    let a := w.arrivals x
    let y := w.branch u r a
    y.card ≤ B ∧ Matching w.D a y (fifo a y) := by
  dsimp only [branch]
  split
  · exact ⟨hu.card.le.trans cap, fifo_serves (serves_all hu.universal x)⟩
  · exact ⟨(w.arrivals_bound x).trans (w.m_le_B₀.trans cap),
      fifo_serves ⟨id, immediate w.D _⟩⟩

private theorem atom (a y v : w.Calendar) (f : Assignment w.H) (p : ℝ) :
    (if y = v ∧ f = fifo a v then p else 0) =
      if f = fifo a y then (if y = v then p else 0) else 0 := by
  by_cases h : y = v <;> simp [h]

/-- Seed 0 uses the chosen calendar. Seed 1 transmits at arrivals only. -/
def Best.online (hu : w.Best π u) (lo : 0 ≤ δ) (hi : δ ≤ 1) :
    w.Online (w.blend δ u) (Fin 2) where
  chance r := if r = 0 then 1 - δ else δ
  nonneg r := by split <;> linarith
  prob := by simp [Fin.sum_univ_two]
  ticks r x := w.branch u r (w.arrivals x)
  assign r x := fifo (w.arrivals x) (w.branch u r (w.arrivals x))
  joint := by
    intro x y f
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [branch, if_true, h10, if_false, blend, mix]
    rw [atom, atom]
    split <;> simp
  step r t a := action a (w.branch u r a) (fifo a (w.branch u r a)) t
  online := by
    intro r x t
    unfold branch
    split
    · exact action_fixed (serves_all hu.universal x) t
    · exact action_immediate _ t

theorem Best.causal (hu : w.Best π u) (lo : 0 ≤ δ) (hi : δ ≤ 1) :
    w.Causal (w.blend δ u) :=
  ⟨Fin 2, inferInstance, ⟨hu.online lo hi⟩⟩

/-- The public prefix laws agree for every fixed calendar, even before testing service. -/
theorem blend_prefix (w : Window) (δ : ℝ) (u : w.Calendar) :
    w.PrefixCausal (w.blend δ u) := by
  intro t x z eq a
  rw [prefixMass, prefixMass, blend_law, blend_law]
  exact mixture_prefix (history t) u _ _ eq δ a

theorem Best.valid (hu : w.Best π u) (cap : w.B₀ ≤ B) (lo : 0 ≤ δ) (hi : δ ≤ 1) :
    w.Valid (w.blend δ u) B δ where
  nonneg x y f := by
    unfold blend
    split
    · exact (mix_prob lo hi u (w.arrivals x)).1 y
    · exact le_rfl
  prob x := by rw [blend_law]; exact (mix_prob lo hi _ _).2
  support x y f hp := by
    rw [(hu.online lo hi).joint] at hp
    by_contra hn
    apply hp.not_ge
    apply sum_nonpos
    intro r _
    split
    · rename_i e
      obtain ⟨rfl, rfl⟩ := e
      exact (hn (hu.branch_ok cap r x)).elim
    · exact le_rfl
  privateTV x := by
    rw [P, Q, blend_law, blend_law]
    exact mix_privacy lo _ _ _

theorem blend_wait (w : Window) (δ : ℝ) (u : w.Calendar) (π : w.Workload) :
    w.W (w.blend δ u) π =
      ∑ x, π.weight x * mean (mix δ u x.val) (wait x.val) := by
  apply sum_congr rfl
  intro x _
  congr 1
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single (fifo x.val y)]
  · simp [blend, arrivals, wait]
  · intro f _ hne
    simp [blend, arrivals, hne]
  · simp

variable (w) in
/-- All equalities are for the same sender and the same workload. -/
structure Attains (s : w.Sender) (π : w.Workload) (δ opt : ℝ) : Prop where
  idle : w.T s 0 = (1 - δ) * w.B₀
  pointwise : ∀ x, w.tx s x = (1 - δ) * w.B₀ + (w.arrivals x).card * δ
  bySize : ∀ r ≤ w.m, w.T s r = (1 - δ) * w.B₀ + (r : ℝ) * δ
  waiting : w.W s π = (1 - δ) * opt

theorem Best.attains (hu : w.Best π u) (lo : 0 ≤ δ) (hi : δ ≤ 1) :
    w.Attains (w.blend δ u) π δ (w.score π u) := by
  have size : w.size u = (w.B₀ : ℝ) := by simp [Window.size, hu.card]
  obtain ⟨_, _, idle, active, waitEq⟩ :=
    joint_attainment lo hi u ∅ (fun x : w.Active ↦ x.val) w.size w.j π.weight
      (fun x y ↦ wait x.val y) size (by simp [Window.size]) (fun _ ↦ rfl)
      (fun x ↦ wait_immediate x.val)
  have pt : ∀ x, w.tx (w.blend δ u) x = (1 - δ) * w.B₀ + (w.arrivals x).card * δ := by
    intro x
    rw [tx, blend_law]
    cases x with
    | none => simpa [arrivals] using idle
    | some a => exact active a
  refine ⟨?_, pt, fun r hr ↦ w.T_exact hr pt, ?_⟩
  · rw [T_zero, Q, blend_law]
    exact idle
  · rw [blend_wait]
    exact waitEq

/-- Waiting at minimum idle cost, for every workload. Necessity ranges over all offline
senders. The single witness simultaneously attaining every bound has a causal implementation.
The cap need not be bounded above by H because calendars are subsets of the H slots. -/
theorem theorem2 (w : Window) {B : ℕ} {δ : ℝ} (cap : w.B₀ ≤ B)
    (lo : 0 ≤ δ) (hi : δ < 1) (π : w.Workload) :
    ∃ u, w.Best π u ∧
      (∀ s, w.Valid s B δ → (1 - δ) * w.B₀ ≤ w.T s 0 ∧
        (w.T s 0 = (1 - δ) * w.B₀ → w.AtMinimum s π δ (w.score π u))) ∧
      w.Valid (w.blend δ u) B δ ∧ w.Causal (w.blend δ u) ∧
      w.PrefixCausal (w.blend δ u) ∧ w.Attains (w.blend δ u) π δ (w.score π u) := by
  obtain ⟨u, hu⟩ := w.best_exists π
  exact ⟨u, hu, fun s hs ↦ ⟨hs.idle_lower, hs.at_minimum hu⟩,
    hu.valid cap lo hi.le, hu.causal lo hi.le, w.blend_prefix δ u, hu.attains lo hi.le⟩

/-- The product order compares all the transmission means and the waiting time
coordinate by coordinate. Membership in the set of costs requires a single sender. -/
def costs (w : Window) (s : w.Sender) (π : w.Workload) : (Fin (w.m + 1) → ℝ) × ℝ :=
  (fun r ↦ w.T s r.val, w.W s π)

/-- In the offline case the sender only has to satisfy the service and privacy conditions. -/
def admissible (w : Window) (B : ℕ) (δ : ℝ) (online : Bool) (s : w.Sender) : Prop :=
  w.Valid s B δ ∧ (online = true → w.Causal s)

/-- The least idle mean and then the least joint cost vector in both sender classes.
The benchmark W₀ is itself the least FIFO score over universal calendars of size B₀. -/
theorem theorem2_minima (w : Window) {B : ℕ} {δ : ℝ} (cap : w.B₀ ≤ B)
    (lo : 0 ≤ δ) (hi : δ < 1) (π : w.Workload) :
    ∃ W₀ : ℝ,
      IsLeast {v | ∃ y : w.Calendar, y.card = w.B₀ ∧ (∀ x, w.feasible x y) ∧
        w.score π y = v} W₀ ∧
      ∀ online : Bool,
        IsLeast {v | ∃ s, w.admissible B δ online s ∧ w.T s 0 = v} ((1 - δ) * w.B₀) ∧
        IsLeast {c | ∃ s, w.admissible B δ online s ∧ w.T s 0 = (1 - δ) * w.B₀ ∧
          w.costs s π = c}
          (fun r : Fin (w.m + 1) ↦ (1 - δ) * w.B₀ + (r.val : ℝ) * δ, (1 - δ) * W₀) := by
  obtain ⟨u, hu, lower, valid, causal, _, eq⟩ := w.theorem2 cap lo hi π
  refine ⟨w.score π u, ⟨⟨u, hu.card, hu.universal, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨y, hy, univY, rfl⟩
    exact hu.least y (by simp [size, hy]) univY
  intro online
  have ok : w.admissible B δ online (w.blend δ u) := ⟨valid, fun _ ↦ causal⟩
  refine ⟨⟨⟨_, ok, eq.idle⟩, ?_⟩, ⟨⟨_, ok, eq.idle, ?_⟩, ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (lower s hs.1).1
  · exact Prod.ext (funext fun r ↦ eq.bySize r.val (Nat.le_of_lt_succ r.isLt)) eq.waiting
  · rintro _ ⟨s, hs, idle, rfl⟩
    have b := (lower s hs.1).2 idle
    exact ⟨fun r ↦ b.bySize r.val (Nat.le_of_lt_succ r.isLt), b.waiting⟩

/-- The idle optimum and the common part require no workload as input. Use a single
arrival at slot zero to instantiate the joint result, leaving all constraints intact. -/
theorem theorem2_idle (w : Window) {B : ℕ} {δ : ℝ} (cap : w.B₀ ≤ B)
    (lo : 0 ≤ δ) (hi : δ < 1) :
    (∀ s, w.Valid s B δ → (1 - δ) * w.B₀ ≤ w.T s 0 ∧
      (w.T s 0 = (1 - δ) * w.B₀ → w.CommonPart s δ)) ∧
    ∃ s, w.Valid s B δ ∧ w.Causal s ∧ w.T s 0 = (1 - δ) * w.B₀ := by
  let a : Fin w.H := ⟨0, w.H_pos⟩
  have hm : 1 ≤ w.m := le_trans (by decide : 1 ≤ 2) w.two
  let x : w.Active := ⟨{a}, singleton_nonempty _, by simpa using hm⟩
  let π : w.Workload :=
    ⟨fun z ↦ if z = x then 1 else 0, fun z ↦ by split <;> simp, by simp⟩
  obtain ⟨u, _, lower, valid, causal, _, eq⟩ := w.theorem2 cap lo hi π
  exact ⟨fun s hs ↦ ⟨(lower s hs).1, fun h ↦ ((lower s hs).2 h).common⟩,
    w.blend δ u, valid, causal, eq.idle⟩

#print axioms arrivals_bijective
#print axioms Best.branch_ok
#print axioms Best.causal
#print axioms blend_prefix
#print axioms Best.valid
#print axioms Best.attains
#print axioms theorem2
#print axioms theorem2_minima
#print axioms theorem2_idle
end
end Handoff.Slots.Window

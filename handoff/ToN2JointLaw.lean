import ToN2Universal

/- Joint laws on observable calendars and service assignments. -/

/-! A sender has a joint law of publicly observed starts and hidden assignments.
All lower bounds apply to arbitrary randomization of the assignment given the starts. -/
namespace Handoff

open Finset
noncomputable section

/-- Agreement of the overlap definition with half the L¹ distance for normalized rows. -/
theorem tv_half_sum {Y : Type} [Fintype Y] {p q : Y → ℝ}
    (hp : ∑ y, p y = 1) (hq : ∑ y, q y = 1) :
    tv p q = (∑ y, |p y - q y|) / 2 := by
  have point : ∀ y, |p y - q y| = p y + q y - 2 * min (p y) (q y) := by
    intro y
    rcases le_total (p y) (q y) with l | l
    · rw [min_eq_left l, abs_of_nonpos (sub_nonpos.mpr l)]
      ring
    · rw [min_eq_right l, abs_of_nonneg (sub_nonneg.mpr l)]
      ring
  simp only [tv, point, sum_sub_distrib, sum_add_distrib, ← mul_sum, hp, hq]
  ring

namespace Slots.Window

variable (w : Window)

/-- Silence and every nonempty trace with at most m reports. -/
abbrev Input := Option w.Active
def arrivals : w.Input → w.Calendar
  | none => ∅
  | some x => x.val

abbrev Sender := w.Input → w.Calendar → Assignment w.H → ℝ

def law (s : w.Sender) (x : w.Input) (y : w.Calendar) : ℝ := ∑ f, s x y f

def P (s : w.Sender) (x : w.Active) := w.law s (some x)
def Q (s : w.Sender) := w.law s none

/-- Service, including the cap, is imposed on every positive joint atom. -/
structure Valid (s : w.Sender) (B : ℕ) (δ : ℝ) : Prop where
  nonneg : ∀ x y f, 0 ≤ s x y f
  prob : ∀ x, ∑ y, w.law s x y = 1
  support : ∀ x y f, 0 < s x y f → y.card ≤ B ∧ Matching w.D (w.arrivals x) y f
  privateTV : ∀ x, tv (w.P s x) (w.Q s) ≤ δ

/-- A workload is used only in the cost objective. -/
structure Workload where
  weight : w.Active → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  prob : ∑ x, weight x = 1

def score (π : w.Workload) (y : w.Calendar) := ∑ x, π.weight x * wait x.val y

structure Best (π : w.Workload) (u : w.Calendar) : Prop where
  card : u.card = w.B₀
  universal : ∀ x, w.feasible x u
  least : ∀ y, w.size y = w.B₀ → (∀ x, w.feasible x y) → w.score π u ≤ w.score π y

theorem best_exists (π : w.Workload) : ∃ u, w.Best π u := by
  obtain ⟨u, hu, hs, hmin⟩ := choose_calendar w.size w.B₀ w.feasible π.weight
    (fun x y ↦ wait x.val y) w.exists_calendar
  exact ⟨u, Nat.cast_inj.mp hu, hs, hmin⟩

def W (s : w.Sender) (π : w.Workload) : ℝ :=
  ∑ x, π.weight x * ∑ y, ∑ f, s (some x) y f * avgDelay x.val f

def tx (s : w.Sender) (x : w.Input) := mean (w.law s x) w.size

def inputs (r : ℕ) := univ.filter fun x : w.Input ↦ (w.arrivals x).card = r

/-- Expected transmissions under the uniform distribution at the specified size. -/
def T (s : w.Sender) (r : ℕ) : ℝ := (∑ x ∈ w.inputs r, w.tx s x) / (w.inputs r).card

theorem inputs_nonempty {r : ℕ} (hr : r ≤ w.m) : (w.inputs r).Nonempty := by
  by_cases h : r = 0
  · exact ⟨none, by simp [inputs, arrivals, h]⟩
  have hc : (w.slice 0 r).card = r := w.card_slice 0 r (by simpa using hr.trans w.fits)
  have he : (w.slice 0 r).Nonempty := card_pos.mp (by omega)
  exact ⟨some ⟨w.slice 0 r, he, hc.le.trans hr⟩, mem_filter.mpr ⟨mem_univ _, hc⟩⟩

theorem T_zero (s : w.Sender) : w.T s 0 = mean (w.Q s) w.size := by
  have he : w.inputs 0 = {none} := by
    ext x
    cases x with
    | none => simp [inputs, arrivals]
    | some x => simp [inputs, arrivals, x.property.1.ne_empty]
  simp [T, he, tx, Q]

theorem T_bound {s : w.Sender} {δ : ℝ} {r : ℕ} (hr : r ≤ w.m)
    (bound : ∀ x, (1 - δ) * w.B₀ + (w.arrivals x).card * δ ≤ w.tx s x) :
    (1 - δ) * w.B₀ + r * δ ≤ w.T s r := by
  unfold T
  have hp : (0 : ℝ) < (w.inputs r).card := Nat.cast_pos.mpr (card_pos.mpr (w.inputs_nonempty hr))
  rw [le_div_iff₀ hp, mul_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  have h := bound x
  rwa [(mem_filter.mp hx).2] at h

theorem T_exact {s : w.Sender} {δ : ℝ} {r : ℕ} (hr : r ≤ w.m)
    (eq : ∀ x, w.tx s x = (1 - δ) * w.B₀ + (w.arrivals x).card * δ) :
    w.T s r = (1 - δ) * w.B₀ + r * δ := by
  unfold T
  have hp : (0 : ℝ) < (w.inputs r).card := Nat.cast_pos.mpr (card_pos.mpr (w.inputs_nonempty hr))
  rw [div_eq_iff hp.ne', mul_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro x hx
  rw [eq x, (mem_filter.mp hx).2]

variable {w} {s : w.Sender} {B : ℕ} {δ : ℝ}

theorem Valid.law_nonneg (h : w.Valid s B δ) (x : w.Input) (y : w.Calendar) :
    0 ≤ w.law s x y := sum_nonneg fun f _ ↦ h.nonneg x y f

theorem Valid.law_support (h : w.Valid s B δ) (x : w.Input) (y : w.Calendar)
    (hy : 0 < w.law s x y) : y.card ≤ B ∧ Serves w.D (w.arrivals x) y := by
  have he : ∃ f, 0 < s x y f := by
    by_contra hn
    exact hy.not_ge (sum_nonpos fun f _ ↦ le_of_not_gt fun hf ↦ hn ⟨f, hf⟩)
  obtain ⟨f, hf⟩ := he
  obtain ⟨hc, hm⟩ := h.support x y f hf
  exact ⟨hc, f, hm⟩

theorem Valid.fifo_lower (h : w.Valid s B δ) (π : w.Workload) :
    (∑ x, π.weight x * mean (w.P s x) (wait x.val)) ≤ w.W s π := by
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (π.nonneg x)
  apply sum_le_sum
  intro y _
  rw [P, law, sum_mul]
  apply sum_le_sum
  intro f _
  rcases (h.nonneg (some x) y f).eq_or_lt with he | hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (wait_le (h.support _ _ _ hp).2) hp.le

#print axioms tv_half_sum
#print axioms best_exists
#print axioms T_bound
#print axioms T_exact
#print axioms Valid.fifo_lower

end Slots.Window
end
end Handoff

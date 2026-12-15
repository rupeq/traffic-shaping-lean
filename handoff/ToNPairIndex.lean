import ToN2JointLaw
import TimerCalendar
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Uniform weights and the triangle of natural indices for distinct arrival pairs. -/

namespace Handoff.Slots.Window
open Finset TrafficShaping.Timer
noncomputable section

/-- The window of the uniform-pair corollary. -/
def pairWindow (n : ℕ) : Window where
  H := horizon n
  m := 2
  D := 8
  two := le_rfl
  fits := by unfold horizon; omega

@[simp] theorem pairWindow_budget (n : ℕ) : (pairWindow n).B₀ = 2 * n + 2 := by
  change ((10 * n + 2) / 10) * 2 + min 2 ((10 * n + 2) % 10) = _
  omega

variable (w : Window)

/-- Extend the inclusion of in-range natural slots by zero outside the window. -/
def slotOf (a : ℕ) : Fin w.H := if ha : a < w.H then ⟨a, ha⟩ else ⟨0, w.H_pos⟩

theorem slotOf_val {a : ℕ} (ha : a < w.H) : (w.slotOf a).val = a := by
  simp [slotOf, ha]

@[simp] theorem slotOf_fin (a : Fin w.H) : w.slotOf a.val = a :=
  Fin.ext (w.slotOf_val a.isLt)

def pairInput (a b : Fin w.H) : w.Active :=
  ⟨{a, b}, by simp, (card_insert_le _ _).trans (by simpa using w.two)⟩

theorem pair_sorted {x : w.Active} (hx : x.val.card = 2) :
    ∃ a b : Fin w.H, a < b ∧ x.val = {a, b} := by
  obtain ⟨a, b, ne, he⟩ := card_eq_two.mp hx
  rcases ne.lt_or_gt with h | h
  · exact ⟨a, b, h, he⟩
  · exact ⟨b, a, h, he.trans (pair_comm _ _)⟩

private theorem pair_unique {a b c d : Fin w.H} (hab : a < b) (hcd : c < d)
    (e : ({a, b} : w.Calendar) = {c, d}) : a = c ∧ b = d := by
  have ha : a ∈ ({c, d} : w.Calendar) := e ▸ mem_insert_self _ _
  have hb : b ∈ ({c, d} : w.Calendar) := by rw [← e]; simp
  simp only [mem_insert, mem_singleton] at ha hb
  omega

/-- Each pair occurs exactly once, with the larger index on the outside. -/
theorem pair_reindex (cost : w.Active → ℝ) :
    (∑ x : w.Active with x.val.card = 2, cost x) =
      ∑ b ∈ range w.H, ∑ a ∈ range b, cost (w.pairInput (w.slotOf a) (w.slotOf b)) := by
  let input : (Σ _ : ℕ, ℕ) → w.Active := fun p ↦ w.pairInput (w.slotOf p.2) (w.slotOf p.1)
  have bounds (p : Σ _ : ℕ, ℕ) (hp : p ∈ (range w.H).sigma range) :
      (w.slotOf p.2).val = p.2 ∧ (w.slotOf p.1).val = p.1 ∧ w.slotOf p.2 < w.slotOf p.1 := by
    obtain ⟨hb, ha⟩ := mem_sigma.mp hp
    rw [mem_range] at ha hb
    have sa := w.slotOf_val (ha.trans hb)
    have sb := w.slotOf_val hb
    exact ⟨sa, sb, by omega⟩
  symm
  refine (sum_sigma (range w.H) range (fun p ↦ cost (input p))).symm.trans ?_
  apply sum_bij (fun p _ ↦ input p)
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, card_pair (bounds p hp).2.2.ne⟩
  · intro p hp q hq e
    obtain ⟨ha, hb, hab⟩ := bounds p hp
    obtain ⟨hc, hd, hcd⟩ := bounds q hq
    have eu := w.pair_unique hab hcd (congrArg Subtype.val e)
    exact Sigma.ext (by omega) (heq_of_eq (by omega))
  · intro x hx
    obtain ⟨a, b, hab, he⟩ := w.pair_sorted (mem_filter.mp hx).2
    refine ⟨⟨b.val, a.val⟩, mem_sigma.mpr ⟨mem_range.mpr b.isLt, mem_range.mpr hab⟩, ?_⟩
    apply Subtype.ext
    simpa [input, pairInput] using he.symm
  · intro p _
    rfl

/-- Number of reports, counted over all pairs. -/
def pairDenom : ℝ := (w.H : ℝ) * (w.H - 1)

theorem pairDenom_pos : 0 < w.pairDenom := by
  have h : (2 : ℝ) ≤ w.H := by exact_mod_cast w.two.trans w.fits
  exact mul_pos (by linarith) (by linarith)

theorem pair_count : (∑ x : w.Active with x.val.card = 2, (2 : ℝ)) = w.pairDenom := by
  rw [w.pair_reindex]
  simp only [sum_const, card_range, nsmul_eq_mul, ← sum_mul]
  have e := congrArg (Int.cast : ℤ → ℝ) (Gap.twice_indices w.H)
  push_cast at e
  rw [mul_comm]
  exact e

/-- The mean within each size-two input receives weight 2 / (H(H−1)).
All other active inputs remain subject to the sender constraints. -/
def uniformPairs : w.Workload where
  weight x := if x.val.card = 2 then 2 / w.pairDenom else 0
  nonneg x := by
    split
    · exact div_nonneg (by norm_num) w.pairDenom_pos.le
    · exact le_rfl
  prob := by
    rw [← sum_filter]
    simp only [div_eq_mul_inv, ← sum_mul, w.pair_count, mul_inv_cancel₀ w.pairDenom_pos.ne']

theorem uniformPairs_weight (x : w.Active) :
    w.uniformPairs.weight x = if x.val.card = 2 then 2 / w.pairDenom else 0 := rfl

/-- Normalization before specializing the inner cost to a particular service policy. -/
theorem uniformPairs_sum (cost : w.Active → ℝ) :
    (∑ x, w.uniformPairs.weight x * cost x) =
      (∑ b ∈ range w.H, ∑ a ∈ range b,
        2 * cost (w.pairInput (w.slotOf a) (w.slotOf b))) / w.pairDenom := by
  simp only [uniformPairs_weight, ite_mul, zero_mul, ← sum_filter]
  rw [w.pair_reindex]
  simp only [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  ring

#print axioms pairWindow_budget
#print axioms pair_reindex
#print axioms pairDenom_pos
#print axioms pair_count
#print axioms uniformPairs
#print axioms uniformPairs_weight
#print axioms uniformPairs_sum
end
end Handoff.Slots.Window

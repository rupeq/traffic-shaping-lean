import ToNPairIndex
import Mathlib.Data.Finset.Sort

/-! Pair delays and arbitrary finite calendars in the two representations. -/

namespace Handoff.Slots.Window
open Finset TrafficShaping.Timer
noncomputable section

variable (w : Window)

/-- Only weights, not the domain of validity of a sender, are restricted to pairs. -/
theorem uniformPairs_W (s : w.Sender) :
    w.W s w.uniformPairs =
      (∑ b ∈ range w.H, ∑ a ∈ range b, ∑ y, ∑ f,
        s (some (w.pairInput (w.slotOf a) (w.slotOf b))) y f *
          (delay {w.slotOf a, w.slotOf b} f : ℝ)) / w.pairDenom := by
  rw [W, w.uniformPairs_sum]
  congr 1
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro a ha
  rw [mem_range] at ha hb
  have ne : w.slotOf a ≠ w.slotOf b := by
    have := w.slotOf_val (ha.trans hb)
    have := w.slotOf_val hb
    omega
  simp only [mul_sum]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro f _
  change 2 * (_ * avgDelay {w.slotOf a, w.slotOf b} f) = _
  rw [avgDelay, card_pair ne]
  push_cast
  ring

/-- Pair service suffices for comparing costs, even before checking other inputs. -/
def ServesPairs (y : w.Calendar) : Prop :=
  ∀ a b : Fin w.H, a < b → Serves w.D {a, b} y

theorem servesPairs_of_universal {y : w.Calendar} (h : ∀ x, w.feasible x y) :
    w.ServesPairs y :=
  fun a b _ ↦ h (w.pairInput a b)

/-- Service slots in the natural indexing of Gap.assignedTotal. -/
def fifoLeft (y : w.Calendar) (a b : ℕ) : ℕ :=
  (fifo {w.slotOf a, w.slotOf b} y (w.slotOf a)).val

def fifoRight (y : w.Calendar) (a b : ℕ) : ℕ :=
  (fifo {w.slotOf a, w.slotOf b} y (w.slotOf b)).val

theorem fifo_pair_delay {y : w.Calendar} (hs : w.ServesPairs y)
    {a b : ℕ} (ha : a < b) (hb : b < w.H) :
    2 * wait {w.slotOf a, w.slotOf b} y =
      (((w.fifoLeft y a b : ℤ) - a + ((w.fifoRight y a b : ℤ) - b) : ℤ) : ℝ) := by
  have sa := w.slotOf_val (ha.trans hb)
  have sb := w.slotOf_val hb
  have lt : w.slotOf a < w.slotOf b := by omega
  have hm := fifo_serves (hs _ _ lt)
  have h₁ : a ≤ w.fifoLeft y a b := le_trans sa.ge (hm.after _ (by simp))
  have h₂ : b ≤ w.fifoRight y a b := le_trans sb.ge (hm.after _ (by simp))
  rw [wait, avgDelay, card_pair lt.ne, delay, sum_pair lt.ne, sa, sb]
  change 2 * (((w.fifoLeft y a b - a + (w.fifoRight y a b - b) : ℕ) : ℝ) / ↑(2 : ℕ)) = _
  rw [Nat.cast_add, Nat.cast_sub h₁, Nat.cast_sub h₂]
  push_cast
  ring

/-- The factor 2 in the weight cancels the division by two reports per input. -/
theorem uniformPairs_score {y : w.Calendar} (hs : w.ServesPairs y) :
    w.score w.uniformPairs y =
      (Gap.assignedTotal w.H (w.fifoLeft y) (w.fifoRight y) : ℝ) / w.pairDenom := by
  rw [score, w.uniformPairs_sum, Gap.assignedTotal]
  simp only [Int.cast_sum]
  congr 1
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro a ha
  exact w.fifo_pair_delay hs (mem_range.mp ha) (mem_range.mp hb)

/-- List a calendar in increasing order. The value outside its index range is unused. -/
def listing (y : w.Calendar) (i : ℕ) : ℕ :=
  if hi : i < y.card then (y.orderEmbOfFin rfl ⟨i, hi⟩).val else 0

theorem listing_spec {y : w.Calendar} {L : ℕ} (hy : y.card = L + 1) :
    Gap.Ordered (w.listing y) L ∧ (∀ i, i ≤ L → w.listing y i < w.H) ∧
      ∀ t : Fin w.H, Gap.Listed (w.listing y) L t.val ↔ t ∈ y := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij hj
    have hi' : i < y.card := by omega
    have hj' : j < y.card := by omega
    rw [listing, dif_pos hi', listing, dif_pos hj']
    exact (y.orderEmbOfFin rfl).strictMono (show (⟨i, hi'⟩ : Fin y.card) < ⟨j, hj'⟩ from hij)
  · intro i hi
    rw [listing, dif_pos (show i < y.card by omega)]
    exact Fin.isLt _
  · intro t
    constructor
    · rintro ⟨i, hi, he⟩
      have hi' : i < y.card := by omega
      rw [listing, dif_pos hi'] at he
      exact Fin.ext he ▸ y.orderEmbOfFin_mem rfl ⟨i, hi'⟩
    · intro ht
      have hr : t ∈ Set.range (y.orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]
        exact ht
      obtain ⟨i, rfl⟩ := hr
      exact ⟨i.val, by omega, by rw [listing, dif_pos i.isLt]⟩

theorem fifo_assigned {y : w.Calendar} {L : ℕ} (hy : y.card = L + 1)
    (hs : w.ServesPairs y) :
    Gap.Assigned (w.listing y) L w.H (w.fifoLeft y) (w.fifoRight y) := by
  intro a b ha hb
  have sa := w.slotOf_val (ha.trans hb)
  have sb := w.slotOf_val hb
  have hm := fifo_serves (hs (w.slotOf a) (w.slotOf b) (by omega))
  have mem := (w.listing_spec hy).2.2
  unfold fifoLeft fifoRight
  refine ⟨?_, ?_, ?_, (mem _).mpr (hm.tick _ (by simp)), (mem _).mpr (hm.tick _ (by simp))⟩
  · have := hm.after (w.slotOf a) (by simp)
    omega
  · have := hm.after (w.slotOf b) (by simp)
    omega
  · intro e
    have := hm.distinct _ (by simp) _ (by simp) (Fin.ext e)
    omega

/-- A lower bound in the slot model for every B₀-tick competitor serving the pairs. -/
theorem pair_score_lower {n : ℕ} (hn : 3 ≤ n) {y : (pairWindow n).Calendar}
    (hy : y.card = (pairWindow n).B₀) (hs : (pairWindow n).ServesPairs y) :
    timerW0 n ≤ (pairWindow n).score (pairWindow n).uniformPairs y := by
  have hc : y.card = (2 * n + 1) + 1 := by rw [hy, pairWindow_budget]
  obtain ⟨ord, bd, _⟩ := (pairWindow n).listing_spec hc
  have low := Gap.calendar_lower hn ord bd ((pairWindow n).fifo_assigned hc hs)
  rw [Gap.timer_total hn] at low
  rw [uniformPairs_score _ hs, timerW0]
  apply div_le_div_of_nonneg_right _ (pairWindow n).pairDenom_pos.le
  exact_mod_cast low

#print axioms uniformPairs_W
#print axioms servesPairs_of_universal
#print axioms fifo_pair_delay
#print axioms uniformPairs_score
#print axioms listing_spec
#print axioms fifo_assigned
#print axioms pair_score_lower
end
end Handoff.Slots.Window

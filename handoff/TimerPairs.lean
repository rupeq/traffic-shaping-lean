import TimerService
import Mathlib.Tactic.LinearCombination

namespace Handoff.Gap
open Finset TrafficShaping.Timer

/-- Total FIFO wait, with exactly one term per unordered pair of distinct slots. -/
def pairTotal (xs : List ℤ) : ℤ :=
  ∑ b ∈ range (span xs), ∑ a ∈ range b,
    ((first xs a : ℤ) - a + ((second xs a b : ℤ) - b))

def single (xs : List ℤ) (a : ℕ) : ℤ := (first xs a : ℤ) - a

def extra (xs : List ℤ) (a b : ℕ) : ℤ := (second xs a b : ℤ) - first xs b

def row (H : ℤ) (xs : List ℤ) (b : ℕ) :=
  (H-1) * single xs b + ∑ a ∈ range b, extra xs a b

lemma pair_occurrences (f : ℕ → ℤ) (H : ℕ) :
    (∑ b ∈ range H, ∑ a ∈ range b, (f a + f b)) =
    (H-1 : ℤ) * ∑ a ∈ range H, f a := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ, ih, sum_range_succ f, sum_add_distrib, sum_const, card_range,
      nsmul_eq_mul]
    push_cast
    ring

lemma pair_rows (xs : List ℤ) :
    pairTotal xs = ∑ b ∈ range (span xs), row (span xs) xs b := by
  calc
    _ = ∑ b ∈ range (span xs), ∑ a ∈ range b,
        (single xs a + single xs b + extra xs a b) := by
      unfold pairTotal
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      unfold single extra
      ring
    _ = _ := by
      have split (b : ℕ) := sum_add_distrib (s := range b)
        (f := fun a ↦ single xs a + single xs b) (g := fun a ↦ extra xs a b)
      simp only [split, row]
      rw [sum_add_distrib, pair_occurrences, sum_add_distrib, mul_sum]

lemma first_zero {xs : List ℤ} (v : Valid xs) :
    (first xs 0 : ℤ) + 1 = 5 - next xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have := v.head
    rw [first, if_pos (width_pos v.head), next]
    unfold width
    omega

lemma first_early {x : ℤ} {xs : List ℤ} {a : ℕ} (h : a < width x) :
    first (x :: xs) a = width x - 1 := by rw [first, if_pos h]

lemma early_extra {x : ℤ} {xs : List ℤ} (v : Valid (x :: xs)) {a b : ℕ}
    (ha : a < b) (hb : b < width x) :
    extra (x :: xs) a b = 5 - next xs := by
  have hw := width_pos v.head
  have e : max b (width x - 1 + 1) = width x := by omega
  rw [extra, second, first_early (ha.trans hb), e,
    first, if_neg (by omega), Nat.sub_self, first, if_pos hb]
  have := first_zero v.tail
  omega

lemma late_extra (x : ℤ) (xs : List ℤ) (a b : ℕ) :
    extra (x :: xs) (width x + a) (width x + b) = extra xs a b := by
  have e : max (width x + b) (width x + first xs a + 1) =
      width x + max b (first xs a + 1) := by omega
  simp only [extra, second, first, if_neg (show ¬width x + a < width x by omega),
    if_neg (show ¬width x + b < width x by omega), Nat.add_sub_cancel_left, e,
    if_neg (show ¬width x + max b (first xs a + 1) < width x by omega)]
  omega

lemma late_row (H : ℤ) (x : ℤ) (xs : List ℤ) (b : ℕ) :
    row H (x :: xs) (width x + b) = row H xs b := by
  have zero : ∑ a ∈ range (width x), extra (x :: xs) a (width x + b) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [mem_range] at ha
    rw [extra, second, first_early ha, max_eq_left (by omega), sub_self]
  have s : single (x :: xs) (width x+b) = single xs b := by
    rw [single, first, if_neg (by omega), Nat.add_sub_cancel_left, single]
    omega
  rw [row, s, sum_range_add, zero, zero_add, row]
  simp only [late_extra]

lemma twice_indices (g : ℕ) :
    2 * (∑ b ∈ range g, (b:ℤ)) = (g:ℤ)*(g-1) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma early_rows (H : ℤ) {x : ℤ} {xs : List ℤ} (v : Valid (x :: xs)) :
    2 * (∑ b ∈ range (width x), row H (x :: xs) b) =
      (5-x)*(4-x)*(H+4-next xs) := by
  have h : (∑ b ∈ range (width x), row H (x :: xs) b) =
      ∑ b ∈ range (width x), ((H-1)*(4-x-(b:ℤ)) + (b:ℤ)*(5-next xs)) := by
    apply sum_congr rfl
    intro b hb
    rw [mem_range] at hb
    have sb : single (x :: xs) b = 4-x-(b:ℤ) := by
      rw [single, first, if_pos hb]
      unfold width at *
      omega
    rw [row, sb]
    congr 1
    calc
      _ = ∑ _ ∈ range b, (5-next xs) :=
        sum_congr rfl (fun _ ha ↦ early_extra v (mem_range.mp ha) hb)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [h, sum_add_distrib, ← mul_sum, ← sum_mul, sum_sub_distrib,
    sum_const, card_range, nsmul_eq_mul]
  have w : (width x : ℤ) = 5-x := by have := v.head; unfold width; omega
  have eq := twice_indices (width x)
  rw [w] at eq ⊢
  linear_combination (6 - next xs - H) * eq

/-- This identity holds for any positive gaps and a final unit gap.
H stays fixed when passing to a tail. -/
theorem rows_cost (H : ℤ) {xs : List ℤ} (v : Valid xs) :
    2 * (∑ b ∈ range (span xs), row H xs b) = cost H xs := by
  induction xs with
  | nil => simp [span, row, single, first, cost]
  | cons x xs ih =>
    rw [span, sum_range_add, mul_add, early_rows H v, cost]
    simp only [late_row, ih v.tail]

theorem pair_cost {xs : List ℤ} (v : Valid xs) :
    2 * pairTotal xs = cost (span xs) xs := by
  rw [pair_rows, rows_cost _ v]

theorem timer_total {n : ℕ} (hn : 3 ≤ n) :
    pairTotal (timer n) = (timerNumerator n : ℤ) := by
  have e := pair_cost (timer_binary hn).valid
  rw [timer_span hn, horizon] at e
  push_cast at e
  rw [timer_cost hn, optimum] at e
  have big : 116 ≤ 200 * n ^ 2 + 60 * n := by omega
  unfold timerNumerator
  rw [Nat.cast_add, Nat.cast_sub big]
  split <;> push_cast at * <;> omega

/-- Pair sum divided by the number of reports in all pairs. -/
noncomputable def pairMean (xs : List ℤ) : ℝ :=
  (pairTotal xs : ℝ) / ((span xs : ℝ) * (span xs - 1))

theorem timer_mean {n : ℕ} (hn : 3 ≤ n) : pairMean (timer n) = timerW0 n := by
  rw [pairMean, timer_total hn, Int.cast_natCast, timer_span hn, timerW0]

theorem timer_best {n : ℕ} (hn : 3 ≤ n) {xs : List ℤ} (v : Valid xs)
    (len : xs.length = 2*n+1) (H : span xs = horizon n) :
    pairTotal (timer n) ≤ pairTotal xs ∧ timerW0 n ≤ pairMean xs := by
  have h := span_eq v
  rw [len, H, horizon] at h
  have s : xs.sum = 4 := by omega
  have bound := timer_optimal hn xs len s v
  have a := pair_cost (timer_binary hn).valid
  have b := pair_cost v
  rw [timer_span hn, horizon] at a
  rw [H, horizon] at b
  push_cast at a b
  rw [← a, ← b] at bound
  have le : pairTotal (timer n) ≤ pairTotal xs := by omega
  refine ⟨le, ?_⟩
  rw [← timer_mean hn, pairMean, pairMean, H, timer_span hn]
  have pos : (1:ℝ) ≤ horizon n := by exact_mod_cast (by unfold horizon; omega : 1 ≤ horizon n)
  exact div_le_div_of_nonneg_right (by exact_mod_cast le)
    (mul_nonneg (by linarith) (by linarith))

#print axioms pair_cost
#print axioms timer_total
#print axioms timer_mean
#print axioms timer_best
end Handoff.Gap

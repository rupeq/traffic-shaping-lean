import Common
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
  Algebra and lower-bound lemmas for the uniform-pair timer section.

  Scheduler-specific facts (which calendars are universal, and which calendar
  attains the finite gap optimum) are deliberately kept separate.  This file
  formalizes the implementation-independent part: a common idle component of
  mass `1 - δ` pays at least the deterministic universal-calendar optimum,
  while the residual component can only add nonnegative waiting time.
-/

namespace TrafficShaping

open scoped BigOperators

namespace Timer

noncomputable section

/-! The integer penalty used when rewriting a gap `g` as `5 - x`. -/

def penalty (x : ℚ) : ℚ := x * (x - 1) / 2

theorem penalty_nonneg (x : ℤ) : 0 ≤ penalty x := by
  have h : 0 ≤ x * (x - 1) := by
    by_cases hx : 0 ≤ x
    · by_cases h1 : 1 ≤ x
      · nlinarith
      · have : x = 0 := by linarith
        simp [this]
    · have hx' : x ≤ 0 := by linarith
      have hxm : x - 1 ≤ 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos hx' hxm
  have hq : (0 : ℚ) ≤ (x : ℚ) * ((x : ℚ) - 1) := by
    exact_mod_cast h
  unfold penalty
  nlinarith

theorem penalty_shift_identity (x y : ℤ) :
    (x : ℚ) * y = penalty (x + y) - penalty x - penalty y := by
  unfold penalty
  ring

theorem penalty_lower_bound (x : ℤ) : (x : ℚ) ≥ -penalty x := by
  have hp := penalty_nonneg (x + 1)
  unfold penalty at hp ⊢
  norm_num at hp ⊢
  nlinarith

theorem gap_choose_five (x : ℤ) :
    ((5 - x : ℤ) : ℚ) * ((4 - x : ℤ) : ℚ) / 2 =
      10 - 4 * (x : ℚ) + penalty x := by
  unfold penalty
  norm_num [Int.cast_sub]
  ring

def chooseTwo (g : ℚ) : ℚ := g * (g - 1) / 2

theorem gap_cost_term_substitution (x q H : ℚ) :
    chooseTwo (5 - x) * (H - 1 + q) =
      (10 - 4 * x + penalty x) * (H - 1 + q) := by
  unfold chooseTwo penalty
  ring

/-! A convenient real-valued form of the timer's closed expression. -/

def horizon (n : ℕ) : ℕ := 10 * n + 2

def timerNumerator (n : ℕ) : ℕ :=
  200 * n ^ 2 + 60 * n - 116 + if n = 3 then 8 else 0

def timerW0 (n : ℕ) : ℝ :=
  (timerNumerator n : ℝ) / ((horizon n : ℝ) * (horizon n - 1))

theorem timerW0_n3 : timerW0 3 = (117 : ℝ) / 62 := by
  norm_num [timerW0, timerNumerator, horizon]

theorem timerW0_n3_mul_denominator :
    timerW0 3 * ((horizon 3 : ℝ) * (horizon 3 - 1)) = 1872 := by
  rw [timerW0_n3]
  norm_num [horizon]

/-!
  General timer lower bound.  `P x y` is the output law for input `x`, `c`
  is the common component of the idle law, and `wait` is a nonnegative
  per-input/per-calendar cost.  The hypothesis `best` says that every
  calendar carrying common mass has cost at least the best universal-calendar
  value `opt`.  This is the counting-to-delay reduction in the proof of the
  waiting theorem.
-/

theorem timer_wait_lower_bound
    {X Y : Type} [Fintype X] [Fintype Y]
    {P : X → Y → ℝ} {c : Y → ℝ} {π : X → ℝ}
    {wait : X → Y → ℝ} {δ opt : ℝ}
    (dom : ∀ x y, c y ≤ P x y)
    (hc : ∀ y, 0 ≤ c y)
    (mass : ∑ y, c y = 1 - δ)
    (weights : ∀ x, 0 ≤ π x)
    (hw : ∀ x y, 0 ≤ wait x y)
    (best : ∀ y, 0 < c y → opt ≤ ∑ x, π x * wait x y) :
    (1 - δ) * opt ≤ ∑ x, π x * Handoff.mean (P x) (wait x) := by
  exact Handoff.workload_bound dom hc mass weights hw best

theorem timer_wait_lower_bound_at_n
    {X Y : Type} [Fintype X] [Fintype Y]
    (n : ℕ)
    {P : X → Y → ℝ} {c : Y → ℝ} {π : X → ℝ}
    {wait : X → Y → ℝ} {δ : ℝ}
    (dom : ∀ x y, c y ≤ P x y)
    (hc : ∀ y, 0 ≤ c y)
    (mass : ∑ y, c y = 1 - δ)
    (weights : ∀ x, 0 ≤ π x)
    (hw : ∀ x y, 0 ≤ wait x y)
    (best : ∀ y, 0 < c y → timerW0 n ≤ ∑ x, π x * wait x y) :
    (1 - δ) * timerW0 n ≤ ∑ x, π x * Handoff.mean (P x) (wait x) := by
  exact timer_wait_lower_bound dom hc mass weights hw best

/-! If the residual/disclosure branch has zero delay, the lower bound is tight. -/

theorem timer_wait_of_zero_residual
    {δ opt W : ℝ}
    (hlower : (1 - δ) * opt ≤ W)
    (hupper : W ≤ (1 - δ) * opt) :
    W = (1 - δ) * opt := by
  exact le_antisymm hupper hlower

theorem timer_wait_formula {δ opt : ℝ} :
    (1 - δ) * opt + δ * 0 = (1 - δ) * opt := by
  ring

end
end Timer
end TrafficShaping

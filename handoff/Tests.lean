import Common

namespace Handoff
open Finset
noncomputable section
variable {X Y I : Type} [Fintype Y]

/-- Every event forced by service has idle probability at least 1 - δ.
The service relation may impose further constraints beyond this event. -/
theorem forced_test {P Q : Y → ℝ} {δ : ℝ}
    (priv : tv P Q ≤ δ) (E : Y → Prop) [DecidablePred E]
    (service : ∀ y, 0 < P y → E y) :
    1 - δ ≤ ∑ y, if E y then Q y else 0 := by
  calc
    _ ≤ ∑ y, min (P y) (Q y) := by unfold tv at priv; linarith
    _ ≤ _ := by
      apply sum_le_sum
      intro y _
      by_cases h : E y
      · rw [if_pos h]; exact min_le_right _ _
      · rw [if_neg h]
        exact le_trans (min_le_left _ _) (le_of_not_gt (fun hp => h (service y hp)))

theorem test_pair {P : X → Y → ℝ} {Q : Y → ℝ} {δ : ℝ}
    (priv : ∀ x, tv (P x) Q ≤ δ)
    {serves : X → Y → Prop} (service : ∀ x y, 0 < P x y → serves x y)
    (N : I → Y → ℕ) (k : I → ℕ)
    (burst : ∀ i, ∃ x, ∀ y, serves x y → k i ≤ N i y)
    (pair : ∀ i j, i ≠ j → ∃ x, ∀ y, serves x y → 0 < N i y ∧ 0 < N j y) :
    (∀ i, 1-δ ≤ ∑ y, if k i ≤ N i y then Q y else 0) ∧
    (∀ i j, i ≠ j → 1-δ ≤ ∑ y, if 0 < N i y ∧ 0 < N j y then Q y else 0) := by
  constructor
  · intro i
    obtain ⟨x,h⟩ := burst i
    exact forced_test (priv x) (fun y => k i ≤ N i y)
      (fun y hy => h y (service x y hy))
  · intro i j hij
    obtain ⟨x,h⟩ := pair i j hij
    exact forced_test (priv x) (fun y => 0 < N i y ∧ 0 < N j y)
      (fun y hy => h y (service x y hy))

/-- The immediate/constant mixture is causal for any notion of prefix equality
under which the immediate schedule preserves the input prefix. -/
theorem mixture_prefix [DecidableEq Y] {A : Type} [DecidableEq A]
    (prefixOf : Y → A) (u v w : Y) (same : prefixOf v = prefixOf w)
    (δ : ℝ) (a : A) :
    (∑ y, mix δ u v y * (if prefixOf y = a then (1:ℝ) else 0)) =
    ∑ y, mix δ u w y * (if prefixOf y = a then (1:ℝ) else 0) := by
  change mean (mix δ u v) (fun y => if prefixOf y = a then 1 else 0) =
    mean (mix δ u w) (fun y => if prefixOf y = a then 1 else 0)
  rw [mix_mean,mix_mean,same]
end
end Handoff

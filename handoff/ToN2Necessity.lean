import Blocks
import Optimal

/-! From service tests to the equality hypotheses of `optimal_at_equality`. -/
namespace Handoff
open Finset
noncomputable section

variable {X Y I : Type} [Fintype I] [Fintype Y]

/-- A partition with positive block quotas. The pair input need only force occupancy. -/
structure BlockTests (I : Type) [Fintype I] (size : Y → ℝ) (z : Y) (B₀ : ℝ)
    (serves : X → Y → Prop) where
  k : I → ℕ
  N : I → Y → ℕ
  positive : ∀ i, 0 < k i
  total : (∑ i, (k i : ℝ)) = B₀
  partition : ∀ y, size y = ∑ i, (N i y : ℝ)
  empty : ∀ y, size y = 0 ↔ y = z
  burst : ∀ i, ∃ x, ∀ y, serves x y → k i ≤ N i y
  pair : ∀ i j, i ≠ j → ∃ x, ∀ y, serves x y → 0 < N i y ∧ 0 < N j y

variable [DecidableEq Y] [Nonempty I]
variable {P : X → Y → ℝ} {Q size : Y → ℝ} {z : Y} {δ B₀ : ℝ}
variable {serves : X → Y → Prop}

/-- At the idle lower bound, every nonempty support point fills every quota.
This also covers a partition consisting of a single block. -/
theorem BlockTests.idle (b : BlockTests I size z B₀ serves)
    (qpos : ∀ y, 0 ≤ Q y) (qprob : ∑ y, Q y = 1)
    (priv : ∀ x, tv (P x) Q ≤ δ)
    (service : ∀ x y, 0 < P x y → serves x y) :
    (1 - δ) * B₀ ≤ mean Q size ∧
    (mean Q size = (1 - δ) * B₀ →
      Q z = δ ∧ (∀ y, 0 < Q y → y ≠ z → ∀ i, b.N i y = b.k i) ∧
      (∀ y, y ≠ z → 0 < Q y → size y = B₀)) := by
  obtain ⟨single, pairs⟩ := test_pair priv service b.N b.k b.burst b.pair
  let E (i : I) := univ.filter fun y ↦ b.k i ≤ b.N i y
  let A (i : I) := univ.filter fun y ↦ 0 < b.N i y
  let k (i : I) : ℝ := b.k i
  let n (i : I) (y : Y) : ℝ := b.N i y
  have hk : ∀ i, 0 < k i := fun i ↦ by unfold k; exact_mod_cast b.positive i
  have hn : ∀ i y, 0 ≤ n i y := fun i y ↦ Nat.cast_nonneg _
  have hs : ∀ i y, y ∈ E i → k i ≤ n i y := by
    intro i y h
    exact Nat.cast_le.mpr (mem_filter.mp h).2
  have he : ∀ i, 1 - δ ≤ qmass Q (E i) := by
    intro i
    rw [qmass_indicator]
    simpa [E] using single i
  constructor
  · rw [← b.total]
    exact block_idle_lower_bound Q size k n E δ qpos (fun i ↦ (hk i).le) hn hs he
      (fun y ↦ (b.partition y).ge)
  intro eq
  rw [← b.total] at eq
  have masses := block_idle_equality Q size k n E δ qpos (fun i ↦ (hk i).le) hk hn hs he
    b.partition eq
  have counts := block_idle_counts Q size k n E δ qpos hk hn hs he b.partition eq
  have binary : ∀ i y, 0 < Q y → b.N i y = if y ∈ E i then b.k i else 0 := by
    intro i y hy
    have h := counts i y hy
    unfold n k at h
    split
    · rw [if_pos ‹_›] at h
      exact Nat.cast_inj.mp h
    · rw [if_neg ‹_›] at h
      exact Nat.cast_eq_zero.mp h
  have occ : ∀ i y, 0 < Q y → (y ∈ A i ↔ y ∈ E i) := by
    intro i y hy
    simp only [A, mem_filter, mem_univ, true_and, binary i y hy]
    by_cases h : y ∈ E i <;> simp [h, b.positive i]
  have ma : ∀ i, qmass Q (A i) = 1 - δ := by
    intro i
    rw [← masses i, qmass_indicator, qmass_indicator]
    apply sum_congr rfl
    intro y _
    rcases (qpos y).eq_or_lt with h|h
    · simp [← h]
    · simp only [occ i y h]
  have pa : ∀ i j, 1 - δ ≤ qmass Q (A i ∩ A j) := by
    intro i j
    by_cases h : i = j
    · subst j
      rw [inter_self, ma]
    · rw [qmass_indicator]
      simpa [A] using pairs i j h
  have sync := (block_event_synchronization Q A δ qpos ma pa).2
  have allA : ∀ y, 0 < Q y → y ≠ z → ∀ i, y ∈ A i := by
    intro y hy hz i
    by_contra h
    apply hz
    rw [← b.empty, b.partition]
    apply sum_eq_zero
    intro j _
    have hj : y ∉ A j := fun hj ↦ hy.ne' (sync j i y hj h)
    simp [A] at hj
    simp [hj]
  have full : ∀ y, 0 < Q y → y ≠ z → ∀ i, b.N i y = b.k i := by
    intro y hy hz i
    rw [binary i y hy, if_pos ((occ i y hy).mp (allA y hy hz i))]
  refine ⟨?_, full, ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty I›
    have hz : z ∉ A i := by
      have l : (b.N i z : ℝ) ≤ size z := by
        rw [b.partition]
        exact single_le_sum (f := fun j ↦ (b.N j z : ℝ))
          (fun j _ ↦ Nat.cast_nonneg _) (mem_univ i)
      rw [(b.empty z).mpr rfl] at l
      intro h
      exact (not_lt_of_ge l) (Nat.cast_pos.mpr (mem_filter.mp h).2)
    have part : ∑ y, Q y = qmass Q (A i) + Q z := by
      have atom : (∑ y, if y = z then Q y else 0) = Q z := by simp
      rw [qmass_indicator, ← atom, ← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      by_cases h : y = z
      · subst y
        simp [hz]
      rcases (qpos y).eq_or_lt with hq|hq
      · simp [h, ← hq]
      · simp [h, allA y hq h i]
    linarith [ma i]
  · intro y hz hy
    refine (b.partition y).trans (Eq.trans ?_ b.total)
    exact sum_congr rfl fun i _ ↦ congrArg Nat.cast (full y hy hz i)

/-- The minimum over all rows, with `none` denoting silence. -/
def row (P : X → Y → ℝ) (Q : Y → ℝ) : Option X → Y → ℝ
  | none => Q
  | some x => P x

/-- All conclusions at equality for the actual idle law. -/
structure EqualityBounds [Fintype X] (P : X → Y → ℝ) (Q size : Y → ℝ) (z : Y)
    (serves : X → Y → Prop) (j π : X → ℝ) (wait : X → Y → ℝ) (δ B₀ opt : ℝ) : Prop where
  empty : Q z = δ
  common : ∀ y, IsLeast (Set.range fun x ↦ row P Q x y) (core Q z y)
  mass : ∑ y, core Q z y = 1 - δ
  universal : ∀ y, 0 < core Q z y → size y = B₀ ∧ ∀ x, serves x y
  exactTV : ∀ x, tv (P x) Q = δ
  pairTV : ∀ x u, tv (P x) (P u) ≤ δ
  transmissions : ∀ x, (1 - δ) * B₀ + j x * δ ≤ mean (P x) size
  workload : (1 - δ) * opt ≤ ∑ x, π x * mean (P x) (wait x)

variable [Fintype X]

theorem BlockTests.necessity (b : BlockTests I size z B₀ serves)
    (qpos : ∀ y, 0 ≤ Q y) (qprob : ∑ y, Q y = 1)
    (ppos : ∀ x y, 0 ≤ P x y) (prob : ∀ x, ∑ y, P x y = 1)
    (priv : ∀ x, tv (P x) Q ≤ δ)
    (service : ∀ x y, 0 < P x y → serves x y)
    {j : X → ℝ} (hj : ∀ x, 0 < j x) (count : ∀ x y, serves x y → j x ≤ size y)
    {π : X → ℝ} (weights : ∀ x, 0 ≤ π x)
    {wait : X → Y → ℝ} (hw : ∀ x y, 0 ≤ wait x y)
    {opt : ℝ} (best : ∀ y, size y = B₀ → (∀ x, serves x y) →
      opt ≤ ∑ x, π x * wait x y) :
    (1 - δ) * B₀ ≤ mean Q size ∧
    (mean Q size = (1 - δ) * B₀ → EqualityBounds P Q size z serves j π wait δ B₀ opt) := by
  obtain ⟨lb, atEq⟩ := b.idle qpos qprob priv service
  refine ⟨lb, fun eq ↦ ?_⟩
  obtain ⟨empty, _, shape⟩ := atEq eq
  have active : ∀ x, P x z = 0 := by
    intro x
    apply le_antisymm _ (ppos x z)
    apply le_of_not_gt
    intro h
    have hc := count x z (service x z h)
    rw [(b.empty z).mpr rfl] at hc
    exact (hj x).not_ge hc
  obtain ⟨hu, ht, hp, hn, hw'⟩ := optimal_at_equality qpos qprob empty shape prob active priv
    service count weights hw best
  refine ⟨empty, ?_, core_mass qprob empty, hu, ht, hp, hn, hw'⟩
  intro y
  constructor
  · by_cases h : y = z
    · obtain ⟨i⟩ := ‹Nonempty I›
      obtain ⟨x, _⟩ := b.burst i
      exact ⟨some x, by simp [row, h, active, core]⟩
    · exact ⟨none, by simp [row, core, h]⟩
  · rintro _ ⟨x, rfl⟩
    cases x with
    | none =>
      change core Q z y ≤ Q y
      unfold core
      split
      · exact qpos _
      · exact le_rfl
    | some x =>
      rw [← (overlap_forced qprob empty (active x) (priv x)).1 y]
      exact min_le_left _ _

#print axioms BlockTests.idle
#print axioms BlockTests.necessity

end
end Handoff

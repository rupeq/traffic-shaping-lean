import Common

/-!
  Finite-law block lemmas used by the minimum-idle-cost argument.

  The statements deliberately quantify over an arbitrary finite output type and
  arbitrary finite block index type.  A block event is the set of schedules
  which contain enough service slots for the corresponding burst.  The proofs
  only use non-negativity of the idle law, the event lower bounds supplied by
  privacy, and finite-sum algebra; no implementation-specific random seed is
  exposed.
-/

namespace Handoff

open Finset
open scoped BigOperators
noncomputable section

variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq Y]

/-- Mass of a finite event under a (not necessarily named) finite law. -/
def qmass (q : Y → ℝ) (E : Finset Y) : ℝ := ∑ y ∈ E, q y

theorem qmass_indicator (q : Y → ℝ) (E : Finset Y) :
    qmass q E = ∑ y, if y ∈ E then q y else 0 := by
  simp [qmass]

theorem qmass_nonneg {q : Y → ℝ} (hq : ∀ y, 0 ≤ q y) (E : Finset Y) :
    0 ≤ qmass q E := by
  rw [qmass_indicator]
  exact sum_nonneg fun y _ ↦ by split <;> simp [hq]

theorem qmass_mono {q : Y → ℝ} (hq : ∀ y, 0 ≤ q y)
    {E F : Finset Y} (hEF : E ⊆ F) : qmass q E ≤ qmass q F := by
  rw [qmass_indicator, qmass_indicator]
  apply sum_le_sum
  intro y _
  by_cases hy : y ∈ E
  · simp [hy, hEF hy]
  · simp only [if_neg hy]
    split <;> simp [hq]

private theorem qmass_split {q : Y → ℝ} (E F : Finset Y) :
    qmass q E = qmass q (E ∩ F) + qmass q (E \ F) := by
  rw [qmass_indicator, qmass_indicator, qmass_indicator, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hE : y ∈ E <;> by_cases hF : y ∈ F <;> simp [hE, hF]

omit [Fintype I] [Fintype Y] [DecidableEq Y] in
private theorem block_event_lower
    (q : Y → ℝ) (k : I → ℝ) (n : I → Y → ℝ)
    (events : I → Finset Y) (δ : ℝ)
    (hq : ∀ y, 0 ≤ q y) (hk : ∀ i, 0 ≤ k i)
    (hserve : ∀ i y, y ∈ events i → k i ≤ n i y)
    (hevent : ∀ i, 1 - δ ≤ qmass q (events i)) (i : I) :
    k i * (1 - δ) ≤ ∑ y ∈ events i, q y * n i y := by
  have hprob : k i * (1 - δ) ≤ k i * qmass q (events i) := by
    exact mul_le_mul_of_nonneg_left (hevent i) (hk i)
  have hcount : k i * qmass q (events i) ≤
      ∑ y ∈ events i, q y * n i y := by
    calc
      k i * qmass q (events i) =
          ∑ y ∈ events i, k i * q y := by
            simp [qmass, Finset.mul_sum]
      _ = ∑ y ∈ events i, q y * k i := by
            apply Finset.sum_congr rfl
            intro y hy
            ring
      _ ≤ ∑ y ∈ events i, q y * n i y := by
            apply Finset.sum_le_sum
            intro y hy
            exact mul_le_mul_of_nonneg_left (hserve i y hy) (hq y)
  exact hprob.trans hcount

omit [DecidableEq Y] in
/--
  Idle lower bound from one burst test per block.

  `n i y` is the number of transmissions in block `i` on schedule `y`,
  `k i` is the number forced by the burst, and `events i` is the feasible
  event.  `cost` may include additional transmissions; this is why the
  pointwise hypothesis is an inequality rather than an equality.
-/
theorem block_idle_lower_bound
    (q cost : Y → ℝ) (k : I → ℝ) (n : I → Y → ℝ)
    (events : I → Finset Y) (δ : ℝ)
    (hq : ∀ y, 0 ≤ q y) (hk : ∀ i, 0 ≤ k i)
    (hn : ∀ i y, 0 ≤ n i y)
    (hserve : ∀ i y, y ∈ events i → k i ≤ n i y)
    (hevent : ∀ i, 1 - δ ≤ qmass q (events i))
    (hcost : ∀ y, (∑ i, n i y) ≤ cost y) :
    (1 - δ) * (∑ i, k i) ≤ ∑ y, q y * cost y := by
  have hblocks : ∀ i, k i * (1 - δ) ≤
      ∑ y ∈ events i, q y * n i y := by
    intro i
    exact block_event_lower q k n events δ hq hk hserve hevent i
  have hsum_blocks :
      (∑ i, k i * (1 - δ)) ≤
        ∑ i, ∑ y ∈ events i, q y * n i y := by
    exact Finset.sum_le_sum (fun i hi ↦ hblocks i)
  have hsum_events :
      (∑ i, ∑ y ∈ events i, q y * n i y) ≤
        ∑ y, ∑ i, q y * n i y := by
    calc
      (∑ i, ∑ y ∈ events i, q y * n i y) ≤
          ∑ i, ∑ y, q y * n i y := by
        apply Finset.sum_le_sum
        intro i hi
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ (events i))
          (fun y hy hnot ↦ mul_nonneg (hq y) (hn i y))
      _ = ∑ y, ∑ i, q y * n i y := by
        exact Finset.sum_comm
  have hsum_cost :
      (∑ y, ∑ i, q y * n i y) ≤ ∑ y, q y * cost y := by
    apply Finset.sum_le_sum
    intro y hy
    calc
      (∑ i, q y * n i y) = q y * (∑ i, n i y) := by
        rw [Finset.mul_sum]
      _ ≤ q y * cost y := by
        exact mul_le_mul_of_nonneg_left (hcost y) (hq y)
  calc
    (1 - δ) * (∑ i, k i) = ∑ i, k i * (1 - δ) := by
      rw [mul_comm, Finset.sum_mul]
    _ ≤ ∑ i, ∑ y ∈ events i, q y * n i y := hsum_blocks
    _ ≤ ∑ y, ∑ i, q y * n i y := hsum_events
    _ ≤ ∑ y, q y * cost y := hsum_cost

/-- The residual paid by one block at the lower-bound equality point. -/
def blockResidual
    (q : Y → ℝ) (k : I → ℝ) (n : I → Y → ℝ)
    (events : I → Finset Y) (δ : ℝ) (i : I) : ℝ :=
  k i * (qmass q (events i) - (1 - δ)) +
    (∑ y ∈ events i, q y * (n i y - k i)) +
    (∑ y ∈ (events i)ᶜ, q y * n i y)

omit [Fintype I] in
private theorem blockResidual_nonneg
    (q : Y → ℝ) (k : I → ℝ) (n : I → Y → ℝ)
    (events : I → Finset Y) (δ : ℝ)
    (hq : ∀ y, 0 ≤ q y) (hk : ∀ i, 0 ≤ k i)
    (hn : ∀ i y, 0 ≤ n i y)
    (hserve : ∀ i y, y ∈ events i → k i ≤ n i y)
    (hevent : ∀ i, 1 - δ ≤ qmass q (events i)) (i : I) :
    0 ≤ blockResidual q k n events δ i := by
  unfold blockResidual
  have hfirst : 0 ≤ k i * (qmass q (events i) - (1 - δ)) := by
    exact mul_nonneg (hk i) (sub_nonneg.mpr (hevent i))
  have hsecond : 0 ≤ ∑ y ∈ events i, q y * (n i y - k i) := by
    apply Finset.sum_nonneg
    intro y hy
    exact mul_nonneg (hq y) (sub_nonneg.mpr (hserve i y hy))
  have hthird : 0 ≤ ∑ y ∈ (events i)ᶜ, q y * n i y := by
    apply Finset.sum_nonneg
    intro y hy
    exact mul_nonneg (hq y) (hn i y)
  linarith

omit [Fintype I] in
private theorem blockResidual_expand
    (q : Y → ℝ) (k : I → ℝ) (n : I → Y → ℝ)
    (events : I → Finset Y) (δ : ℝ) (i : I) :
    blockResidual q k n events δ i =
      (∑ y, q y * n i y) - (1 - δ) * k i := by
  have hmul : (∑ y ∈ events i, q y * k i) =
      qmass q (events i) * k i := by
    simp [qmass, Finset.sum_mul]
  have hsplit := Finset.sum_add_sum_compl (events i) (fun y ↦ q y * n i y)
  unfold blockResidual
  simp only [mul_sub, sum_sub_distrib, hmul]
  linarith

private theorem blockResidual_sum_eq_gap
    (q cost : Y → ℝ) (k : I → ℝ) (n : I → Y → ℝ)
    (events : I → Finset Y) (δ : ℝ)
    (hcost_eq : ∀ y, cost y = ∑ i, n i y)
    (hmean : ∑ y, q y * cost y = (1 - δ) * (∑ i, k i)) :
    (∑ i, blockResidual q k n events δ i) = 0 := by
  have hexpand : ∀ i, blockResidual q k n events δ i =
      (∑ y, q y * n i y) - (1 - δ) * k i := by
    intro i
    exact blockResidual_expand q k n events δ i
  calc
    (∑ i, blockResidual q k n events δ i) =
        ∑ i, ((∑ y, q y * n i y) - (1 - δ) * k i) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hexpand i
    _ = (∑ y, q y * (∑ i, n i y)) -
          (1 - δ) * (∑ i, k i) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.mul_sum]
      · rw [Finset.mul_sum]
    _ = (∑ y, q y * cost y) - (1 - δ) * (∑ i, k i) := by
      congr 1
      apply Finset.sum_congr rfl
      intro y hy
      rw [hcost_eq y]
    _ = 0 := by linarith

private theorem blockResidual_zero
    (q cost : Y → ℝ) (k : I → ℝ) (n : I → Y → ℝ)
    (events : I → Finset Y) (δ : ℝ)
    (hq : ∀ y, 0 ≤ q y) (hk : ∀ i, 0 ≤ k i)
    (hn : ∀ i y, 0 ≤ n i y)
    (hserve : ∀ i y, y ∈ events i → k i ≤ n i y)
    (hevent : ∀ i, 1 - δ ≤ qmass q (events i))
    (hcost_eq : ∀ y, cost y = ∑ i, n i y)
    (hmean : ∑ y, q y * cost y = (1 - δ) * (∑ i, k i)) :
    ∀ i, blockResidual q k n events δ i = 0 := by
  have hres_nonneg : ∀ i, 0 ≤ blockResidual q k n events δ i := by
    intro i
    exact blockResidual_nonneg q k n events δ hq hk hn hserve hevent i
  have hres_sum : (∑ i, blockResidual q k n events δ i) = 0 :=
    blockResidual_sum_eq_gap q cost k n events δ hcost_eq hmean
  have hres_zero : ∀ i, blockResidual q k n events δ i = 0 := by
    intro i
    have hle : blockResidual q k n events δ i ≤
        ∑ j, blockResidual q k n events δ j := by
      exact Finset.single_le_sum (fun j hj ↦ hres_nonneg j)
        (Finset.mem_univ i)
    linarith [hres_sum, hres_nonneg i]
  exact hres_zero

/--
  Equality in the block idle bound forces every positive block to be seen with
  exactly the common mass `1 - δ`.  This is the finite-sum equality step in the
  proof of the minimum-idle-cost theorem.

  Pairwise burst tests are intentionally not needed here; they enter the next
  theorem to synchronize the resulting events.
-/
theorem block_idle_equality
    (q cost : Y → ℝ) (k : I → ℝ) (n : I → Y → ℝ)
    (events : I → Finset Y) (δ : ℝ)
    (hq : ∀ y, 0 ≤ q y) (hk : ∀ i, 0 ≤ k i)
    (hkpos : ∀ i, 0 < k i) (hn : ∀ i y, 0 ≤ n i y)
    (hserve : ∀ i y, y ∈ events i → k i ≤ n i y)
    (hevent : ∀ i, 1 - δ ≤ qmass q (events i))
    (hcost_eq : ∀ y, cost y = ∑ i, n i y)
    (hmean : ∑ y, q y * cost y = (1 - δ) * (∑ i, k i)) :
    ∀ i, qmass q (events i) = 1 - δ := by
  have hres_zero := blockResidual_zero q cost k n events δ hq hk hn hserve hevent hcost_eq hmean
  intro i
  have hfirst_le : k i * (qmass q (events i) - (1 - δ)) ≤
      blockResidual q k n events δ i := by
    unfold blockResidual
    have h2 : 0 ≤ ∑ y ∈ events i, q y * (n i y - k i) := by
      apply Finset.sum_nonneg
      intro y hy
      exact mul_nonneg (hq y) (sub_nonneg.mpr (hserve i y hy))
    have h3 : 0 ≤ ∑ y ∈ (events i)ᶜ, q y * n i y := by
      apply Finset.sum_nonneg
      intro y hy
      exact mul_nonneg (hq y) (hn i y)
    linarith
  have hfirst : k i * (qmass q (events i) - (1 - δ)) = 0 := by
    have hnonneg : 0 ≤ k i * (qmass q (events i) - (1 - δ)) := by
      exact mul_nonneg (hk i) (sub_nonneg.mpr (hevent i))
    linarith [hres_zero i, hfirst_le]
  rcases mul_eq_zero.mp hfirst with hkzero | hmasszero
  · exact (ne_of_gt (hkpos i)) hkzero |>.elim
  · linarith

omit [Fintype I] in
/--
  Pairwise burst tests synchronize all equality events up to q-null sets.
  The conclusion is stated both as a zero mass of the symmetric difference
  direction and pointwise on positive-mass schedules.
-/
theorem block_event_synchronization
    (q : Y → ℝ) (events : I → Finset Y) (δ : ℝ)
    (hq : ∀ y, 0 ≤ q y)
    (hmass : ∀ i, qmass q (events i) = 1 - δ)
    (hpair : ∀ i j, 1 - δ ≤ qmass q (events i ∩ events j)) :
    (∀ i j, qmass q (events i \ events j) = 0) ∧
    (∀ i j y, y ∈ events i → y ∉ events j → q y = 0) := by
  have hzero : ∀ i j, qmass q (events i \ events j) = 0 := by
    intro i j
    have hsplit := qmass_split (q := q) (events i) (events j)
    have hnonneg : 0 ≤ qmass q (events i \ events j) := qmass_nonneg hq _
    have hinter_le : qmass q (events i ∩ events j) ≤
        qmass q (events i) := by
      linarith [hsplit, hnonneg]
    have hge : qmass q (events i) ≤ qmass q (events i ∩ events j) := by
      rw [hmass i]
      exact hpair i j
    linarith [hsplit, hinter_le, hge]
  constructor
  · exact hzero
  · intro i j y hiy hny
    have hmem : y ∈ events i \ events j := by
      exact Finset.mem_sdiff.mpr ⟨hiy, hny⟩
    have hsingle : q y ≤ qmass q (events i \ events j) := by
      unfold qmass
      refine Finset.single_le_sum (f := fun z ↦ q z) ?_ hmem
      intro z hz
      exact hq z
    have hnonneg_y := hq y
    linarith [hsingle, hzero i j]

/-- The expected excess vanishes term by term, including schedules outside the event. -/
theorem block_idle_counts
    (q cost : Y → ℝ) (k : I → ℝ) (n : I → Y → ℝ)
    (events : I → Finset Y) (δ : ℝ)
    (hq : ∀ y, 0 ≤ q y) (hk : ∀ i, 0 < k i) (hn : ∀ i y, 0 ≤ n i y)
    (hserve : ∀ i y, y ∈ events i → k i ≤ n i y)
    (hevent : ∀ i, 1 - δ ≤ qmass q (events i))
    (hcost_eq : ∀ y, cost y = ∑ i, n i y)
    (hmean : mean q cost = (1 - δ) * (∑ i, k i)) :
    ∀ i y, 0 < q y → n i y = if y ∈ events i then k i else 0 := by
  have hk' := fun i ↦ (hk i).le
  have mass := block_idle_equality q cost k n events δ hq hk' hk hn hserve hevent hcost_eq hmean
  intro i y hy
  have gap := blockResidual_zero q cost k n events δ hq hk' hn hserve hevent hcost_eq hmean i
  rw [blockResidual_expand, sub_eq_zero] at gap
  have hle : ∀ t ∈ univ, q t * (if t ∈ events i then k i else 0) ≤ q t * n i t := by
    intro t _
    apply mul_le_mul_of_nonneg_left _ (hq t)
    split
    · exact hserve i t ‹_›
    · exact hn i t
  have heq : (∑ t, q t * (if t ∈ events i then k i else 0)) = ∑ t, q t * n i t := by
    rw [gap, ← mass i, qmass_indicator, sum_mul]
    apply sum_congr rfl
    intro t _
    split <;> simp
  exact mul_left_cancel₀ hy.ne' ((sum_eq_sum_iff_of_le hle).mp heq y (mem_univ _)).symm

#print axioms block_idle_lower_bound
#print axioms block_idle_equality
#print axioms block_idle_counts
#print axioms block_event_synchronization

end
end Handoff

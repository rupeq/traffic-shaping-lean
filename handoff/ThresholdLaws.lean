import ThresholdCounting

/-! Finite laws, TV, and a coupling estimate for deterministic maps of a common seed. -/
namespace HandoffThreshold
open Finset Handoff
noncomputable section
variable {Ω Y X : Type} [Fintype Ω] [Fintype Y]

def Probability (p : Y → ℝ) : Prop := (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1

/-- Symmetric event privacy with multiplicative factor c. -/
def EventPrivate (p q : Y → ℝ) (c d : ℝ) : Prop :=
  ∀ E : Finset Y, (∑ y ∈ E, p y) ≤ c * (∑ y ∈ E, q y) + d ∧
    (∑ y ∈ E, q y) ≤ c * (∑ y ∈ E, p y) + d

variable {p q : Y → ℝ} {c d : ℝ}

/-- The overlap convention in Common agrees with the paper's half L¹ distance. -/
theorem tv_abs (hp : Probability p) (hq : Probability q) :
    tv p q = (1 / 2 : ℝ) * ∑ y, |p y - q y| := by
  have eq (y : Y) : |p y - q y| = p y + q y - 2 * min (p y) (q y) := by
    rcases le_total (p y) (q y) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp only [tv, eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, hp.2, hq.2]
  ring

theorem tv_symm (p q : Y → ℝ) : tv p q = tv q p := by simp [tv, min_comm]

theorem event_le_tv (hp : Probability p) (E : Finset Y) :
    (∑ y ∈ E, p y) ≤ (∑ y ∈ E, q y) + tv p q := by
  have h : (∑ y ∈ E, (p y - q y)) ≤ ∑ y, (p y - min (p y) (q y)) := by
    apply le_trans (b := ∑ y ∈ E, (p y - min (p y) (q y)))
    · exact sum_le_sum fun y _ ↦ sub_le_sub_left (min_le_right _ _) _
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ ↦ sub_nonneg.mpr (min_le_left _ _))
  rw [sum_sub_distrib, sum_sub_distrib, hp.2] at h
  unfold tv
  linarith

theorem tv_le_of_event (hp : Probability p)
    (bound : ∀ E : Finset Y, (∑ y ∈ E, p y) ≤ (∑ y ∈ E, q y) + d) : tv p q ≤ d := by
  let E := univ.filter fun y ↦ q y ≤ p y
  have h : (∑ y ∈ E, (p y - q y)) = ∑ y, (p y - min (p y) (q y)) := by
    unfold E
    rw [sum_filter]
    refine sum_congr rfl fun y _ ↦ ?_
    by_cases h : q y ≤ p y
    · rw [if_pos h, min_eq_right h]
    · rw [if_neg h, min_eq_left (le_of_not_ge h), sub_self]
  rw [sum_sub_distrib, sum_sub_distrib, hp.2] at h
  unfold tv
  linarith [bound E]

theorem tv_event_private (hp : Probability p) (hq : Probability q)
    (hc : 1 ≤ c) (hd : tv p q ≤ d) : EventPrivate p q c d := by
  intro E
  have h₁ := event_le_tv (q := q) hp E
  have h₂ := event_le_tv (q := p) hq E
  rw [tv_symm q p] at h₂
  have hp' := mul_le_mul_of_nonneg_right hc (sum_nonneg (s := E) fun y _ ↦ hp.1 y)
  have hq' := mul_le_mul_of_nonneg_right hc (sum_nonneg (s := E) fun y _ ↦ hq.1 y)
  constructor <;> linarith

theorem tv_iff_events (hp : Probability p) (hq : Probability q) :
    tv p q ≤ d ↔ EventPrivate p q 1 d :=
  ⟨tv_event_private hp hq le_rfl, fun h ↦
    tv_le_of_event hp (fun E ↦ by simpa using (h E).1)⟩

/-- The probability of an idle schedule failing a test is bounded even when
privacy has a multiplicative factor. -/
theorem forbidden (hp : Probability p) (priv : EventPrivate p q c d)
    (miss : Y → Prop) [DecidablePred miss] (service : ∀ y, 0 < p y → ¬miss y) :
    (∑ y, if miss y then q y else 0) ≤ d := by
  have zero : ∑ y ∈ univ.filter miss, p y = 0 := by
    apply sum_eq_zero
    intro y hy
    exact le_antisymm (le_of_not_gt (fun h ↦ service y h (mem_filter.mp hy).2)) (hp.1 _)
  have h := (priv (univ.filter miss)).2
  rw [zero, mul_zero, zero_add, sum_filter] at h
  exact h

/-- The obstruction only needs to hold on the support of the given law. -/
theorem supported_obstruction {N : ℕ} (hn : 0 < N) (burst : Fin N → X)
    (miss : X → Y → Prop) [∀ x, DecidablePred (miss x)] (hq : Probability q)
    (cap : ∀ x, loss miss q x ≤ d) (fails : ∀ y, 0 < q y → ∃ i, miss (burst i) y) :
    1 / (N : ℝ) ≤ d := by
  classical
  let bad (x : X) (y : Y) := miss x y ∨ q y = 0
  refine obstruction bad hn burst ?_ ⟨q, hq.1, hq.2, ?_⟩
  · intro y
    rcases (hq.1 y).eq_or_lt with he|hl
    · exact ⟨⟨0, hn⟩, Or.inr he.symm⟩
    · obtain ⟨i, hi⟩ := fails y hl
      exact ⟨i, Or.inl hi⟩
  · intro x
    apply le_trans _ (cap x)
    apply sum_le_sum
    intro y _
    by_cases h : q y = 0 <;> simp [bad, h]

variable [DecidableEq Y]

def push (w : Ω → ℝ) (f : Ω → Y) (y : Y) := ∑ t, if f t = y then w t else 0

omit [Fintype Y] in
theorem push_event (w : Ω → ℝ) (f : Ω → Y) (E : Finset Y) :
    (∑ y ∈ E, push w f y) = ∑ t, if f t ∈ E then w t else 0 := by
  unfold push
  rw [sum_comm]
  exact sum_congr rfl fun t _ ↦ sum_ite_eq E (f t) (fun _ ↦ w t)

theorem push_prob {w : Ω → ℝ} (hw : Probability w) (f : Ω → Y) :
    Probability (push w f) := by
  refine ⟨fun y ↦ sum_nonneg fun t _ ↦ ?_, ?_⟩
  · split
    · exact hw.1 _
    · exact le_rfl
  · simp [push_event, hw.2]

omit [Fintype Y] in
theorem push_witness {w : Ω → ℝ} {f : Ω → Y} {y : Y}
    (hy : 0 < push w f y) : ∃ t, f t = y := by
  by_contra! h
  simp [push, h] at hy

theorem push_tv {w : Ω → ℝ} (hw : Probability w) (f g : Ω → Y)
    (bad : Ω → Prop) [DecidablePred bad] (safe : ∀ t, ¬bad t → f t = g t)
    (cap : (∑ t, if bad t then w t else 0) ≤ d) :
    tv (push w f) (push w g) ≤ d := by
  apply tv_le_of_event (push_prob hw f)
  intro E
  rw [push_event, push_event]
  apply le_trans _ (add_le_add_right cap _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t _
  by_cases h : bad t
  · rw [if_pos h]
    have := hw.1 t
    split_ifs <;> linarith
  · rw [if_neg h, safe t h, add_zero]

end
end HandoffThreshold

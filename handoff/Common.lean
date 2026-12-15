import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite output-law part of Theorem 2. X indexes all nonempty inputs, Y all
calendars. Costs are in transmissions or waiting slots per report. -/
namespace Handoff
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Overlap convention for TV on probability laws. -/
def tv (p q : Y → ℝ) : ℝ := 1 - ∑ y, min (p y) (q y)

def mean (p cost : Y → ℝ) : ℝ := ∑ y, p y * cost y

variable [DecidableEq Y]

def core (q : Y → ℝ) (z : Y) (y : Y) : ℝ := if y = z then 0 else q y

theorem core_mass {q : Y → ℝ} {z : Y} {δ : ℝ}
    (hq : ∑ y, q y = 1) (hz : q z = δ) :
    ∑ y, core q z y = 1 - δ := by
  calc
    _ = ∑ y, (q y - if y = z then q y else 0) := by
      apply sum_congr rfl
      intro y _
      by_cases h : y = z <;> simp [core,h]
    _ = _ := by rw [sum_sub_distrib, hq]; simp [hz]

/-- If the idle atom consumes the TV budget, the overlap is forced
point by point. This does not assume any shared implementation randomness. -/
theorem overlap_forced {q p : Y → ℝ} {z : Y} {δ : ℝ}
    (hq : ∑ y, q y = 1) (hz : q z = δ) (hp : p z = 0)
    (priv : tv p q ≤ δ) :
    (∀ y, min (p y) (q y) = core q z y) ∧ tv p q = δ := by
  have le : ∀ y ∈ univ, min (p y) (q y) ≤ core q z y := by
    intro y _
    by_cases h : y = z
    · subst y; simp [core,hp]
    · simp [core,h]
  have he : (∑ y, min (p y) (q y)) = ∑ y, core q z y := by
    apply le_antisymm (sum_le_sum le)
    rw [core_mass hq hz]
    unfold tv at priv
    linarith
  exact ⟨fun y => (sum_eq_sum_iff_of_le le).mp he y (mem_univ _),
    by rw [tv,he,core_mass hq hz]; ring⟩

omit [DecidableEq Y] in theorem shared_tv {c p r : Y → ℝ} {δ : ℝ}
    (mass : ∑ y, c y = 1 - δ) (hp : ∀ y, c y ≤ p y) (hr : ∀ y, c y ≤ r y) :
    tv p r ≤ δ := by
  have le : (∑ y, c y) ≤ ∑ y, min (p y) (r y) :=
    sum_le_sum (fun y _ => le_min (hp y) (hr y))
  unfold tv
  linarith

omit [Fintype X] in theorem shared_universal {P : X → Y → ℝ} {q : Y → ℝ} {z : Y} {δ : ℝ}
    (hq : ∑ y, q y = 1) (hz : q z = δ) (hp : ∀ x, P x z = 0)
    (priv : ∀ x, tv (P x) q ≤ δ)
    {serves : X → Y → Prop} (service : ∀ x y, 0 < P x y → serves x y) :
    (∀ x y, core q z y ≤ P x y) ∧
    (∀ y, 0 < core q z y → ∀ x, serves x y) ∧
    (∀ x, tv (P x) q = δ) ∧ (∀ x u, tv (P x) (P u) ≤ δ) := by
  have eq := fun x => overlap_forced hq hz (hp x) (priv x)
  have dom : ∀ x y, core q z y ≤ P x y := by
    intro x y
    rw [← (eq x).1 y]
    exact min_le_left _ _
  exact ⟨dom, fun y hy x => service x y (lt_of_lt_of_le hy (dom x y)),
    fun x => (eq x).2, fun x u => shared_tv (core_mass hq hz) (dom x) (dom u)⟩

omit [DecidableEq Y] in
/-- Count bound for a single active input of size j. -/
theorem transmission_bound {p c size : Y → ℝ} {δ B j : ℝ}
    (h : ∀ y, c y ≤ p y) (hc : ∀ y, 0 ≤ c y)
    (mass : ∑ y, c y = 1 - δ) (prob : ∑ y, p y = 1)
    (small : ∀ y, 0 < c y → size y = B) (active : ∀ y, 0 < p y → j ≤ size y) :
    (1 - δ) * B + j * δ ≤ mean p size := by
  have rem : (∑ y, (p y - c y)) = δ := by rw [sum_sub_distrib,prob,mass]; ring
  calc
    _ = ∑ y, (c y * B + j * (p y - c y)) := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, rem, mass]
    _ ≤ _ := by
      apply sum_le_sum
      intro y _
      have e : c y * B = c y * size y := by
        rcases (hc y).eq_or_lt with he|hl
        · rw [← he, zero_mul, zero_mul]
        · rw [small y hl]
      rw [e]
      rcases (h y).eq_or_lt with he|hl
      · rw [he]; simp
      · have hj := active y (lt_of_le_of_lt (hc y) hl)
        nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hj)]

omit [DecidableEq Y] in
/-- Arbitrary workload, including inputs with weight zero. The deterministic
per-calendar optimum is a lower bound for every common calendar. -/
theorem workload_bound {P : X → Y → ℝ} {c : Y → ℝ} {π : X → ℝ}
    {wait : X → Y → ℝ} {δ opt : ℝ} (dom : ∀ x y, c y ≤ P x y)
    (hc : ∀ y, 0 ≤ c y) (mass : ∑ y, c y = 1 - δ)
    (weights : ∀ x, 0 ≤ π x) (hw : ∀ x y, 0 ≤ wait x y)
    (best : ∀ y, 0 < c y → opt ≤ ∑ x, π x * wait x y) :
    (1-δ)*opt ≤ ∑ x, π x * mean (P x) (wait x) := by
  calc
    _ = ∑ y, c y * opt := by rw [← sum_mul, mass]
    _ ≤ ∑ y, c y * ∑ x, π x * wait x y := by
      apply sum_le_sum
      intro y _
      rcases (hc y).eq_or_lt with he|hl
      · simp [← he]
      · exact mul_le_mul_of_nonneg_left (best y hl) hl.le
    _ = ∑ x, π x * mean c (wait x) := by
      simp only [mean,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (weights x)
      exact sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (dom x y) (hw x y))

/-- The same first branch is used for every input. The immediate branch
sends at arrival slots and has zero waiting time. -/
def mix (δ : ℝ) (u v y : Y) : ℝ :=
  (if y = u then 1 - δ else 0) + (if y = v then δ else 0)

theorem mix_prob {δ : ℝ} (lo : 0 ≤ δ) (hi : δ ≤ 1) (u v : Y) :
    (∀ y, 0 ≤ mix δ u v y) ∧ (∑ y, mix δ u v y) = 1 := by
  constructor
  · intro y
    unfold mix
    exact add_nonneg (by split <;> linarith) (by split <;> linarith)
  · simp [mix,sum_add_distrib]

theorem mix_mean (δ : ℝ) (u v : Y) (f : Y → ℝ) :
    mean (mix δ u v) f = (1-δ)*f u + δ*f v := by
  simp [mean,mix,add_mul,sum_add_distrib,ite_mul]

theorem mix_privacy {δ : ℝ} (lo : 0 ≤ δ) (u v z : Y) :
    tv (mix δ u v) (mix δ u z) ≤ δ := by
  apply shared_tv (c := fun y => if y = u then 1-δ else 0)
  · simp
  all_goals
    intro y
    unfold mix
    exact le_add_of_nonneg_right (by split <;> linarith)

theorem joint_attainment {δ B : ℝ} (lo : 0 ≤ δ) (hi : δ ≤ 1)
    (u z : Y) (im : X → Y) (cost : Y → ℝ) (j π : X → ℝ) (w : X → Y → ℝ)
    (hu : cost u = B) (hz : cost z = 0)
    (hiCost : ∀ x, cost (im x) = j x) (hiWait : ∀ x, w x (im x) = 0) :
    (∀ x, (∀ y, 0 ≤ mix δ u (im x) y) ∧ (∑ y, mix δ u (im x) y) = 1) ∧
    (∀ x, tv (mix δ u (im x)) (mix δ u z) ≤ δ) ∧
    mean (mix δ u z) cost = (1-δ)*B ∧
    (∀ x, mean (mix δ u (im x)) cost = (1-δ)*B + j x*δ) ∧
    (∑ x, π x * mean (mix δ u (im x)) (w x)) = (1-δ)*∑ x, π x * w x u := by
  refine ⟨fun x => mix_prob lo hi u (im x), fun x => mix_privacy lo u (im x) z,
    by simp [mix_mean,hu,hz], ?_, ?_⟩
  · intro x
    rw [mix_mean,hu,hiCost,mul_comm δ]
  · rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mix_mean,hiWait]; ring

end
end Handoff

import Common
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp

/-! Section III-A. Minimax loss in the finite coverage game. The two
applications differ only in which ticks may be deleted. -/
namespace Handoff
open Finset
noncomputable section
variable {X Y : Type} [Fintype Y]

/-- Sources of randomness can be arbitrary real weights on calendars.
A test is missed if no assignment exists on the chosen calendar. -/
def loss (miss : X → Y → Prop) [∀ x, DecidablePred (miss x)] (p : Y → ℝ) (x : X) :=
  ∑ y, if miss x y then p y else 0

def possible (miss : X → Y → Prop) [∀ x, DecidablePred (miss x)] (d : ℝ) : Prop :=
  ∃ p : Y → ℝ, (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1 ∧ ∀ x, loss miss p x ≤ d

variable (miss : X → Y → Prop) [∀ x, DecidablePred (miss x)]
variable {N m : ℕ}

theorem obstruction (n : 0 < N) (burst : Fin N → X)
    (fails : ∀ y, ∃ i, miss (burst i) y)
    {d : ℝ} (hd : possible miss d) : 1 / (N:ℝ) ≤ d := by
  obtain ⟨p,hp,total,cap⟩ := hd
  have hn : (0:ℝ) < N := by exact_mod_cast n
  apply (div_le_iff₀ hn).mpr
  calc
    (1:ℝ) = ∑ y, p y := total.symm
    _ ≤ ∑ y, ∑ i, if miss (burst i) y then p y else 0 := by
      apply sum_le_sum
      intro y _
      obtain ⟨i,hi⟩ := fails y
      apply le_trans (b := if miss (burst i) y then p y else 0)
      · rw [if_pos hi]
      · exact single_le_sum (f:=fun i => if miss (burst i) y then p y else 0)
          (fun j _ => by split; exact hp y; exact le_rfl) (mem_univ i)
    _ = ∑ i, loss miss p (burst i) := by rw [sum_comm]; rfl
    _ ≤ ∑ _ : Fin N, d := sum_le_sum (fun i _ => cap (burst i))
    _ = d*N := by simp [mul_comm]

/-- Delete one of N*m selectable ticks. No injectivity of the resulting
schedule map is needed. A fixed service assignment uses at most m ticks. -/
theorem deletion (n : 0 < N) (hm : 0 < m)
    (del : Fin N × Fin m → Y)
    (used : X → Finset (Fin N × Fin m))
    (small : ∀ x, (used x).card ≤ m)
    (safe : ∀ x t, t ∉ used x → ¬miss x (del t)) :
    possible miss (1 / (N:ℝ)) := by
  classical
  have hn : (0:ℝ) < N := by exact_mod_cast n
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let w : ℝ := 1 / ((N:ℝ)*m)
  have hw : 0 ≤ w := div_nonneg zero_le_one (mul_pos hn hm').le
  let p := fun y => ∑ t, if del t = y then w else 0
  refine ⟨p,fun y => sum_nonneg (fun _ _ => by split; exact hw; exact le_rfl),?_,?_⟩
  · unfold p
    rw [sum_comm]
    simp [Fintype.card_prod,w]
    <;> field_simp
  · intro x
    unfold loss p
    have swap (y : Y) : (if miss x y then ∑ t, if del t = y then w else 0 else 0) = ∑ t, if miss x y then (if del t = y then w else 0) else 0 := by by_cases h : miss x y <;> simp [h]
    simp only [swap]
    rw [sum_comm]
    calc
      _ ≤ ∑ t, if t ∈ used x then w else 0 := by
        apply sum_le_sum
        intro t _
        have eq : (∑ y, if miss x y then (if del t = y then w else 0) else 0) =
            if miss x (del t) then w else 0 := by
          calc
            _ = ∑ y, if del t = y then (if miss x y then w else 0) else 0 := by
              apply sum_congr rfl
              intro y _
              by_cases h : del t = y <;> simp [h]
            _ = _ := by simp
        rw [eq]
        by_cases h : t ∈ used x
        · rw [if_pos h]; split; exact le_rfl; exact hw
        · rw [if_neg h, if_neg (safe x t h)]
      _ = ((used x).card : ℝ)*w := by rw [← sum_filter]; simp
      _ ≤ (m:ℝ)*w := mul_le_mul_of_nonneg_right (by exact_mod_cast small x) hw
      _ = _ := by unfold w; field_simp
end
end Handoff

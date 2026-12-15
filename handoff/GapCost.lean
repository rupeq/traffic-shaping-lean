import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Twice the pair cost, in integer arithmetic. The list stores xᵢ = 5 - gᵢ
and the omitted final gap of one has deficit 4. -/
namespace Handoff.Gap
def next : List ℤ → ℤ
  | [] => 4
  | x :: _ => x

def cost (H : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => (5-x)*(4-x)*(H+4-next xs) + cost H xs

def pen (x : ℤ) := x*(x-1)
def correction (H : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => pen x * (H+4-next xs) + 8*x*next xs + correction H xs

theorem expansion (H : ℤ) (xs : List ℤ) :
    cost H xs = (20 * (xs.length:ℤ) - 8 * xs.sum) * (H+4) -
      20 * (xs.sum - next xs + 4) + correction H xs := by
  induction xs with
  | nil => simp [cost,next,correction]
  | cons x xs ih =>
    simp only [cost,ih,List.length_cons,Int.natCast_add,Int.natCast_one,
      List.sum_cons,next,correction,pen]
    ring

theorem excess (n : ℕ) {xs : List ℤ} (len : xs.length = 2*n+1) (sum : xs.sum = 4) :
    cost (10*n+2) xs = 2*(200*(n:ℤ)^2 + 60*n -116) +
      (20*next xs + correction (10*n+2) xs) := by
  rw [expansion,len,sum]
  push_cast
  ring
end Handoff.Gap

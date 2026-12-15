import GapCost
namespace Handoff.Gap
lemma nn (x : ℤ) : 0 ≤ pen x := by
  unfold pen
  rcases le_or_gt x 0 with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)
lemma prod (x y t : ℤ) (ht : t = 0 ∨ t = 1) :
    8*t*(x+y-1) - 4*pen x - 4*pen y ≤ 8*x*y := by
  have a := nn (x+y)
  have b := nn (x+y-1)
  unfold pen at *
  rcases ht with rfl|rfl <;> nlinarith
lemma neg (x : ℤ) : -2*x ≤ pen x := by
  have a := nn (x+1)
  unfold pen at *
  nlinarith

lemma bound (H t : ℤ) (h : 32 ≤ H) (ht : t = 0 ∨ t = 1)
    (xs : List ℤ) (ne : xs ≠ []) (ok : ∀ x ∈ xs, x ≤ 4) :
    8*t*(2*xs.sum - next xs - (xs.length:ℤ)+1) + 10*pen (next xs) ≤ correction H xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have a := mul_nonneg (sub_nonneg.mpr h) (nn x)
    rw [correction]
    cases xs with
    | nil =>
      simp only [next,correction,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
      push_cast
      rcases ht with rfl|rfl <;> nlinarith [neg x,nn x]
    | cons y ys =>
      have hy := ok y (by simp)
      specialize ih (by simp) (fun z hz => ok z (by simp [hz]))
      simp only [List.length_cons, List.sum_cons,next,Int.natCast_add,Int.natCast_one] at ih ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hy) (nn x), nn x, nn y, prod x y t ht]

def optimum (n : ℕ) : ℤ := 2*(200*(n:ℤ)^2 + 60*n -116 + if n=3 then 8 else 0)

theorem lower (n : ℕ) (hn : 3 ≤ n) (xs : List ℤ)
    (len : xs.length = 2*n+1) (sum : xs.sum = 4) (ok : ∀ x ∈ xs, x ≤ 4) :
    optimum n ≤ cost (10*n+2) xs := by
  have ne : xs ≠ [] := by intro e; simp [e] at sum
  have b := bound (10*n+2) (if n=3 then 1 else 0) (by omega)
    (by split <;> simp) xs ne ok
  rw [sum,len] at b
  rw [excess n len sum]
  unfold optimum
  by_cases h : n=3
  · subst n
    norm_num at b ⊢
    linarith [neg (next xs),nn (next xs)]
  · simp [h] at b ⊢
    linarith [neg (next xs)]
end Handoff.Gap

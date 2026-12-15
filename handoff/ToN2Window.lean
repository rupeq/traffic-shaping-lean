import ToN2FIFO
import ToN2Necessity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin

namespace Handoff.Slots
open Finset
noncomputable section

structure Window where
  H : ℕ
  m : ℕ
  D : ℕ
  two : 2 ≤ m
  fits : m ≤ H

namespace Window
variable (w : Window)

abbrev Calendar := Trace w.H
abbrev Active := {x : w.Calendar // x.Nonempty ∧ x.card ≤ w.m}
def size (y : w.Calendar) : ℝ := y.card
def j (x : w.Active) : ℝ := w.size x.val
def feasible (x : w.Active) (y : w.Calendar) := Serves w.D x.val y

def L := w.D + w.m
def B₀ := (w.H / w.L) * w.m + min w.m (w.H % w.L)
def n := (w.H - 1) / w.L
abbrev Block := Fin (w.n + 1)
def start (i : w.Block) := i.val * w.L
def stop (i : w.Block) := min w.H (w.start i + w.L)
def k (i : w.Block) := min w.m (w.stop i - w.start i)

theorem L_pos : 0 < w.L := by have := w.two; unfold L; omega
theorem H_pos : 0 < w.H := by have := w.two; have := w.fits; omega

theorem n_bounds : w.n * w.L < w.H ∧ w.H ≤ w.n * w.L + w.L := by
  have h := Nat.div_mul_le_self (w.H - 1) w.L
  have h' := Nat.lt_div_mul_add (a := w.H - 1) w.L_pos
  have := w.H_pos
  unfold n
  omega

theorem start_lt (i : w.Block) : w.start i < w.H :=
  lt_of_le_of_lt (Nat.mul_le_mul_right w.L (Nat.le_of_lt_succ i.isLt)) w.n_bounds.1

theorem start_stop (i : w.Block) : w.start i < w.stop i := by
  exact lt_min (w.start_lt i) (Nat.lt_add_of_pos_right w.L_pos)

theorem k_pos (i : w.Block) : 0 < w.k i :=
  lt_min (by have := w.two; omega) (Nat.sub_pos_of_lt (w.start_stop i))

theorem k_bounds (i : w.Block) :
    w.k i ≤ w.m ∧ w.start i + w.k i ≤ w.stop i ∧
    w.stop i ≤ w.start i + w.D + w.k i ∧ w.stop i ≤ w.H := by
  have h := w.start_stop i
  have l : w.stop i ≤ w.start i + (w.D + w.m) := min_le_right _ _
  unfold k
  exact ⟨min_le_left _ _, by omega, by omega, min_le_left _ _⟩

/-- The last block is always nonempty, and may itself have full length. -/
theorem quota_sum : ∑ i, w.k i = w.B₀ := by
  have hn := w.n_bounds
  have hl := w.L_pos
  have hml : w.m ≤ w.L := by unfold L; omega
  have full : ∀ i : Fin w.n, w.k i.castSucc = w.m := by
    intro i
    have le : i.val * w.L + w.L ≤ w.n * w.L := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ i.isLt
    simp only [k, stop, start, Fin.val_castSucc]
    omega
  have last : w.k (Fin.last w.n) = min w.m (w.H - w.n * w.L) := by
    simp only [k, stop, start, Fin.val_last]
    omega
  rw [Fin.sum_univ_castSucc, last]
  simp only [full, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  unfold B₀
  by_cases he : w.H = (w.n + 1) * w.L
  · have hd : w.H / w.L = w.n + 1 := Nat.div_eq_of_lt_le he.ge (by
      rw [Nat.succ_mul (w.n + 1)]; omega)
    rw [Nat.mod_eq_sub_mul_div, hd, Nat.mul_comm w.L, ← he, Nat.succ_mul]
    rw [Nat.succ_mul] at he
    omega
  · have hd : w.H / w.L = w.n := Nat.div_eq_of_lt_le hn.1.le (by
      rw [Nat.succ_mul] at he ⊢
      omega)
    rw [Nat.mod_eq_sub_mul_div, hd, Nat.mul_comm w.L]

theorem m_le_B₀ : w.m ≤ w.B₀ := by
  unfold B₀
  by_cases h : w.H < w.L
  · simp [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, min_eq_left w.fits]
  · have hq : 1 ≤ w.H / w.L := (Nat.le_div_iff_mul_le w.L_pos).mpr (by simp; omega)
    exact le_trans (by simpa using Nat.mul_le_mul_right w.m hq) (Nat.le_add_right _ _)

def bin (a : Fin w.H) : w.Block :=
  ⟨a.val / w.L, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩

theorem bin_eq (a : Fin w.H) (i : w.Block) :
    w.bin a = i ↔ w.start i ≤ a.val ∧ a.val < w.stop i := by
  constructor
  · rintro rfl
    exact ⟨Nat.div_mul_le_self _ _, lt_min a.isLt (Nat.lt_div_mul_add w.L_pos)⟩
  · intro h
    apply Fin.ext
    apply Nat.div_eq_of_lt_le h.1
    rw [Nat.succ_mul]
    exact lt_of_lt_of_le h.2 (min_le_right _ _)

def N (i : w.Block) (y : w.Calendar) := (y.filter (fun a ↦ w.bin a = i)).card

theorem partition (y : w.Calendar) : ∑ i, w.N i y = y.card := by
  simpa [N] using sum_card_fiberwise_eq_card_filter y univ w.bin

def slice (s k : ℕ) : w.Calendar := univ.filter fun a ↦ s ≤ a.val ∧ a.val < s + k

theorem in_slice (s k : ℕ) (a : Fin w.H) :
    a ∈ w.slice s k ↔ s ≤ a.val ∧ a.val < s + k := by simp [slice]

theorem card_slice (s k : ℕ) (hk : s + k ≤ w.H) : (w.slice s k).card = k := by
  refine Eq.trans ?_ (card_range k)
  apply card_bij (fun a _ ↦ a.val - s)
  · intro a ha
    rw [mem_range]
    have := (w.in_slice s k a).mp ha
    omega
  · intro a ha b hb eq
    have := (w.in_slice s k a).mp ha
    have := (w.in_slice s k b).mp hb
    omega
  · intro a ha
    rw [mem_range] at ha
    exact ⟨⟨s + a, by omega⟩, (w.in_slice _ _ _).mpr (by simp; omega), by simp⟩

theorem stays {x y : w.Calendar} {f : Assignment w.H} (h : Matching w.D x y f)
    (i : w.Block) {a : Fin w.H} (ha : a ∈ x) (early : a ∈ w.slice (w.start i) (w.k i)) :
    w.bin (f a) = i := by
  obtain ⟨hl, hr⟩ := (w.in_slice _ _ _).mp early
  rw [w.bin_eq]
  refine ⟨hl.trans (h.after a ha), lt_min (f a).isLt ?_⟩
  have := h.deadline a ha
  have := (w.k_bounds i).1
  unfold L
  omega

theorem burst (i : w.Block) :
    ∃ x, ∀ y, w.feasible x y → w.k i ≤ w.N i y := by
  let s := w.slice (w.start i) (w.k i)
  obtain ⟨hm, hk, _, hh⟩ := w.k_bounds i
  have hc : s.card = w.k i := w.card_slice _ _ (hk.trans hh)
  refine ⟨⟨s, card_pos.mp (hc.symm ▸ w.k_pos i), hc.le.trans hm⟩, ?_⟩
  rintro y ⟨f, hf⟩
  apply hc.ge.trans
  apply card_le_card_of_injOn f
  · intro a ha
    exact mem_filter.mpr ⟨hf.tick a ha, w.stays hf i ha ha⟩
  · exact fun a ha b hb ↦ hf.distinct a ha b hb

def head (i : w.Block) : Fin w.H := ⟨w.start i, w.start_lt i⟩

theorem pair (i j : w.Block) :
    ∃ x, ∀ y, w.feasible x y → 0 < w.N i y ∧ 0 < w.N j y := by
  let s : w.Calendar := {w.head i, w.head j}
  have hc : s.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  refine ⟨⟨s, by simp [s], hc.trans w.two⟩, ?_⟩
  rintro y ⟨f, hf⟩
  have occ : ∀ l, w.head l ∈ s → 0 < w.N l y := by
    intro l hl
    have he : w.head l ∈ w.slice (w.start l) (w.k l) :=
      (w.in_slice _ _ _).mpr ⟨le_rfl, Nat.lt_add_of_pos_right (w.k_pos l)⟩
    exact card_pos.mpr ⟨f (w.head l), mem_filter.mpr ⟨hf.tick _ hl, w.stays hf l hl he⟩⟩
  exact ⟨occ i (by simp [s]), occ j (by simp [s])⟩

/-- All block hypotheses are consequences of the slot model. -/
def tests : BlockTests w.Block w.size ∅ w.B₀ w.feasible where
  k := w.k
  N := w.N
  positive := w.k_pos
  total := by rw [← Nat.cast_sum, w.quota_sum]
  partition := fun y ↦ by rw [← Nat.cast_sum, w.partition]; rfl
  empty := fun y ↦ by simp [size]
  burst := w.burst
  pair := fun i j _ ↦ w.pair i j

#print axioms tests

end Window
end
end Handoff.Slots

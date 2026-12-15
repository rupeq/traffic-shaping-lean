import Deletion
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin

/-! Concrete slots, service, and two counting arguments for Section III-A. -/
namespace HandoffThreshold
open Finset Handoff
noncomputable section

abbrev Calendar (H : ℕ) := ↥(range H).powerset
abbrev Input (H m : ℕ) := ↥((range H).powerset.filter fun x ↦ x.card ≤ m)

def before (y : Finset ℕ) (r : ℕ) := y.filter (· < r)

def reserve (H m : ℕ) := Ico (H - m) H

/-- An assignment has a value only of interest on the given arrival set.
The calendar bound supplies the truncation of the deadline at H-1. -/
def Assigns (D : ℕ) (x y : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  Set.InjOn f x ∧ ∀ a ∈ x, f a ∈ y ∧ a ≤ f a ∧ f a ≤ a + D

def Serves (D : ℕ) (x y : Finset ℕ) : Prop := ∃ f, Assigns D x y f

variable {H m D N : ℕ}

theorem input_bound (x : Input H m) : x.val ⊆ range H ∧ x.val.card ≤ m := by
  simpa only [mem_filter, mem_powerset] using x.property

def idle (H m : ℕ) : Input H m := ⟨∅, by simp⟩

theorem Assigns.restrict_calendar {x y z : Finset ℕ} {f : ℕ → ℕ}
    (hf : Assigns D x y f) (hz : x.image f ⊆ z) : Assigns D x z f :=
  ⟨hf.1, fun a ha ↦ ⟨hz (mem_image_of_mem f ha), (hf.2 a ha).2⟩⟩

theorem Assigns.erase {x y : Finset ℕ} {f : ℕ → ℕ} {s : ℕ}
    (hf : Assigns D x y f) (hs : s ∉ x.image f) : Assigns D x (y.erase s) f := by
  apply hf.restrict_calendar
  intro b hb
  refine mem_erase.mpr ⟨fun h ↦ hs (h ▸ hb), ?_⟩
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  exact (hf.2 a ha).1

/-- Each served burst consumes a disjoint set of ticks in the budgeted pool.
The pool can be a prefix of the observed calendar. Demands may vary. -/
theorem budget_miss (burst : Fin N → Input H m) (block : Fin N → Finset ℕ)
    (sep : ∀ i j, i ≠ j → Disjoint (block i) (block j))
    (y pool : Finset ℕ)
    (forced : ∀ i a, a ∈ (burst i).val → ∀ s ∈ y, a ≤ s → s ≤ a + D →
      s ∈ block i ∧ s ∈ pool)
    (budget : pool.card < ∑ i, (burst i).val.card) :
    ∃ i, ¬ Serves D (burst i).val y := by
  classical
  by_contra! h
  choose f hf using h
  let used (i : Fin N) := (burst i).val.image (f i)
  have loc (i) {s} (hs : s ∈ used i) : s ∈ block i ∧ s ∈ pool := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    obtain ⟨hy, hlo, hhi⟩ := (hf i).2 a ha
    exact forced i a ha _ hy hlo hhi
  have disj : (↑(univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint used := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj ↦
      disjoint_left.mp (sep i j hij) (loc i hi).1 (loc j hj).1
  apply budget.not_ge
  calc
    _ = ∑ i, (used i).card := sum_congr rfl fun i _ ↦ (card_image_iff.mpr (hf i).1).symm
    _ = (univ.biUnion used).card := (card_biUnion disj).symm
    _ ≤ pool.card := card_le_card (by
      intro s hs
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hs
      exact (loc i hi).2)

/-- A terminal burst forces the reserve and hence constrains the earlier prefix. -/
theorem terminal_budget {B : ℕ} {y : Finset ℕ} (hm : m ≤ H) (hy : y ⊆ range H)
    (cap : y.card ≤ B) (served : Serves D (reserve H m) y) :
    reserve H m ⊆ y ∧ (before y (H - m)).card + m ≤ B := by
  obtain ⟨f, hf⟩ := served
  have sub : (reserve H m).image f ⊆ reserve H m := by
    apply image_subset_iff.mpr
    intro a ha
    obtain ⟨hs, hlo, _⟩ := hf.2 a ha
    exact mem_Ico.mpr ⟨(mem_Ico.mp ha).1.trans hlo, mem_range.mp (hy hs)⟩
  have eq := eq_of_subset_of_card_le sub (card_image_iff.mpr hf.1).ge
  have res : reserve H m ⊆ y := by
    rw [← eq]
    exact image_subset_iff.mpr fun a ha ↦ (hf.2 a ha).1
  refine ⟨res, ?_⟩
  have disj : Disjoint (before y (H - m)) (reserve H m) :=
    disjoint_left.mpr fun _ hp hr ↦ (mem_filter.mp hp).2.not_ge (mem_Ico.mp hr).1
  have h := (card_le_card (union_subset (filter_subset _ y) res :
    before y (H - m) ∪ reserve H m ⊆ y)).trans cap
  rw [card_union_of_disjoint disj, reserve, Nat.card_Ico] at h
  omega

/-- Among injectively indexed deletions only the ticks of the chosen
assignment need be marked. This is the witness bound in the deletion lemma. -/
def marked (tick : Fin N × Fin m → ℕ) (used : Finset ℕ) :=
  univ.filter fun t ↦ tick t ∈ used

theorem marked_small {tick : Fin N × Fin m → ℕ} (inj : Function.Injective tick)
    {x : Finset ℕ} (small : x.card ≤ m) (f : ℕ → ℕ) :
    (marked tick (x.image f)).card ≤ m := by
  have sub : (marked tick (x.image f)).image tick ⊆ x.image f :=
    image_subset_iff.mpr fun _ ht ↦ (mem_filter.mp ht).2
  rw [← card_image_of_injective _ inj]
  exact (card_le_card sub).trans (card_image_le.trans small)

theorem deletion_from_assignments {Y : Type} [Fintype Y] (hn : 0 < N) (hm : 0 < m)
    (tick : Fin N × Fin m → ℕ) (inj : Function.Injective tick)
    (del : Fin N × Fin m → Y) (cal : Y → Finset ℕ) (U : Finset ℕ)
    (erase : ∀ t, cal (del t) = U.erase (tick t))
    (univService : ∀ x : Input H m, Serves D x.val U)
    [∀ x : Input H m, DecidablePred fun y ↦ ¬ Serves D x.val (cal y)] :
    possible (fun (x : Input H m) y ↦ ¬ Serves D x.val (cal y)) (1 / (N : ℝ)) := by
  choose f hf using univService
  apply deletion _ hn hm del (fun x ↦ marked tick (x.val.image (f x)))
  · exact fun x ↦ marked_small inj (input_bound x).2 _
  · intro x t ht bad
    rw [erase] at bad
    exact bad ⟨f x, (hf x).erase (fun h ↦ ht (mem_filter.mpr ⟨mem_univ t, h⟩))⟩

end
end HandoffThreshold

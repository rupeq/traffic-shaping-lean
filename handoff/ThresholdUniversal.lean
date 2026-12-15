import ThresholdBlocks

/-! The last ticks of each block form a universal calendar. A concrete
prefix-consistent service assignment is used both for deletion and for repair. -/
namespace HandoffThreshold
open Finset
noncomputable section

theorem before_eq_iff {x y : Finset ℕ} {r : ℕ} :
    before x r = before y r ↔ ∀ a < r, (a ∈ x ↔ a ∈ y) := by
  constructor
  · intro h a ha
    have := Finset.ext_iff.mp h a
    simpa [before, ha] using this
  · intro h
    ext a
    by_cases ha : a < r
    · simp [before, ha, h a ha]
    · simp [before, ha]

namespace Layout
variable (L : Layout)

def tail (i : ℕ) := Ico (L.first i) (L.stop i)
def U := (range (L.n + 1)).biUnion L.tail

theorem tail_sub (i : ℕ) : L.tail i ⊆ Ico (L.start i) (L.stop i) := by
  intro a ha
  obtain ⟨hl, hu⟩ := mem_Ico.mp ha
  exact mem_Ico.mpr ⟨(Nat.le_add_right _ _).trans hl, hu⟩

theorem mem_U {s : ℕ} : s ∈ L.U ↔ ∃ i ≤ L.n, s ∈ L.tail i := by
  simp [U, Nat.lt_succ_iff]

theorem U_card : L.U.card = L.B₀ := by
  have sep : (↑(range (L.n + 1)) : Set ℕ).PairwiseDisjoint L.tail := by
    intro i _ j _ hij
    exact Disjoint.mono (L.tail_sub i) (L.tail_sub j) (L.intervals_disjoint hij)
  unfold U
  rw [card_biUnion sep, ← L.demand_sum]
  apply sum_congr rfl
  intro i _
  rw [tail, Nat.card_Ico]
  unfold first stop demand
  omega

theorem U_bound : L.U ⊆ range L.H := by
  intro a ha
  obtain ⟨i, hi, h⟩ := L.mem_U.mp ha
  exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp h).2 (L.stop_bound hi))

theorem U_reserve : reserve L.H L.m ⊆ L.U := by
  intro a ha
  obtain ⟨hl, hu⟩ := mem_Ico.mp ha
  obtain ⟨hi, ha₁, ha₂⟩ := L.index_bounds hu
  refine L.mem_U.mpr ⟨_, hi, mem_Ico.mpr ⟨?_, ha₂⟩⟩
  have hb := L.stop_bound hi
  unfold stop at hb
  unfold first
  omega

theorem B₀_le : L.B₀ ≤ L.H := by
  simpa [L.U_card] using card_le_card L.U_bound

theorem reserve_card (hm : L.m ≤ L.H) : (reserve L.H L.m).card = L.m := by
  rw [reserve, Nat.card_Ico]
  omega

theorem reserve_bound : reserve L.H L.m ⊆ range L.H :=
  fun _ ha ↦ mem_range.mpr (mem_Ico.mp ha).2

def terminal : Input L.H L.m :=
  ⟨reserve L.H L.m, mem_filter.mpr ⟨mem_powerset.mpr L.reserve_bound, by
    rw [reserve, Nat.card_Ico]
    omega⟩⟩

theorem prefix_budget {B : ℕ} {y : Finset ℕ} (hm : L.m ≤ L.H)
    (hy : y ⊆ range L.H) (cap : y.card ≤ B) (res : reserve L.H L.m ⊆ y) :
    (before y (L.H - L.m)).card + L.m ≤ B := by
  apply (terminal_budget (D := L.D) hm hy cap _).2
  exact ⟨id, Set.injOn_id _, fun a ha ↦ ⟨res ha, le_rfl, Nat.le_add_right _ _⟩⟩

/-- Count earlier arrivals of this block. -/
def rank (x : Finset ℕ) (i a : ℕ) := (x.filter (fun b ↦ L.start i ≤ b ∧ b < a)).card

theorem rank_dist (x : Finset ℕ) {i a : ℕ} (lo : L.start i ≤ a) :
    L.start i + L.rank x i a ≤ a := by
  have h : x.filter (fun b ↦ L.start i ≤ b ∧ b < a) ⊆ Ico (L.start i) a :=
    fun _ hb ↦ mem_Ico.mpr (mem_filter.mp hb).2
  have h' := card_le_card h
  rw [Nat.card_Ico] at h'
  unfold rank
  omega

theorem rank_lt {x : Finset ℕ} {a : ℕ} (ha : a ∈ x) (i : ℕ) :
    L.rank x i a < x.card := by
  apply card_lt_card
  refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨a, ha, ?_⟩
  simp

theorem rank_strict {x : Finset ℕ} {i a b : ℕ} (ha : a ∈ x)
    (lo : L.start i ≤ a) (lt : a < b) : L.rank x i a < L.rank x i b := by
  apply card_lt_card
  rw [ssubset_def]
  constructor
  · intro s hs
    obtain ⟨hx, h₁, h₂⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hx, h₁, h₂.trans lt⟩
  · intro h
    have h' := h (mem_filter.mpr ⟨ha, lo, lt⟩)
    exact (lt_irrefl a) (mem_filter.mp h').2.2

/-- Serve at the later of the arrival and the tick of the same rank. -/
def send (x : Finset ℕ) (a : ℕ) :=
  max a (L.first (a / L.period) + L.rank x (a / L.period) a)

theorem send_ge (x : Finset ℕ) (a : ℕ) : a ≤ L.send x a := le_max_left _ _

theorem send_bounds (x : Input L.H L.m) {a : ℕ} (ha : a ∈ x.val) :
    L.send x.val a ∈ L.tail (a / L.period) ∧ L.send x.val a ≤ a + L.D := by
  obtain ⟨hx, small⟩ := input_bound x
  obtain ⟨_, hlo, hhi⟩ := L.index_bounds (mem_range.mp (hx ha))
  have hr := (L.rank_lt ha (a / L.period)).trans_le small
  have hd := L.rank_dist x.val hlo
  have hw := L.width_le (a / L.period)
  change L.width (a / L.period) ≤ L.D + L.m at hw
  unfold stop at hhi
  rw [tail, mem_Ico]
  unfold send first stop
  omega

theorem send_strict (x : Input L.H L.m) {a b : ℕ} (ha : a ∈ x.val) (hab : a < b) :
    L.send x.val a < L.send x.val b := by
  obtain ⟨_, lo, _⟩ := L.index_bounds (mem_range.mp ((input_bound x).1 ha))
  rcases (Nat.div_le_div_right (c := L.period) hab.le).eq_or_lt with he|hl
  · have hr := L.rank_strict ha lo hab
    unfold send
    rw [← he]
    omega
  · have h₁ := (mem_Ico.mp (L.send_bounds x ha).1).2
    have h₂ : L.start (b / L.period) ≤ b := Nat.div_mul_le_self _ _
    exact h₁.trans_le ((L.stop_le hl).trans (h₂.trans (L.send_ge _ _)))

theorem assignment (x : Input L.H L.m) : Assigns L.D x.val L.U (L.send x.val) := by
  constructor
  · intro a ha b hb he
    rcases lt_trichotomy a b with hl|heq|hg
    · exact ((L.send_strict x ha hl).ne he).elim
    · exact heq
    · exact ((L.send_strict x hb hg).ne he.symm).elim
  · intro a ha
    have hi := (L.index_bounds (mem_range.mp ((input_bound x).1 ha))).1
    obtain ⟨ht, hd⟩ := L.send_bounds x ha
    exact ⟨L.mem_U.mpr ⟨_, hi, ht⟩, L.send_ge _ _, hd⟩

theorem universal (x : Input L.H L.m) : Serves L.D x.val L.U := ⟨_, L.assignment x⟩

def realTicks (x : Input L.H L.m) := x.val.image (L.send x.val)

theorem real_sub (x : Input L.H L.m) : L.realTicks x ⊆ L.U :=
  image_subset_iff.mpr fun a ha ↦ ((L.assignment x).2 a ha).1

theorem real_card (x : Input L.H L.m) : (L.realTicks x).card ≤ L.m :=
  card_image_le.trans (input_bound x).2

theorem send_prefix {x z : Finset ℕ} {r a : ℕ} (same : before x r = before z r)
    (ha : a < r) : L.send x a = L.send z a := by
  have eq : ∀ i, L.rank x i a = L.rank z i a := by
    intro i
    unfold rank
    congr 1
    ext b
    by_cases hb : b < a
    · simp [before_eq_iff.mp same b (hb.trans ha), hb]
    · simp [hb]
  simp [send, eq]

theorem real_prefix {x z : Input L.H L.m} {r : ℕ}
    (same : before x.val r = before z.val r) :
    before (L.realTicks x) r = before (L.realTicks z) r := by
  have imp (u v : Input L.H L.m) (eq : before u.val r = before v.val r)
      (s : ℕ) (hs : s < r) (hu : s ∈ L.realTicks u) : s ∈ L.realTicks v := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    have hl := lt_of_le_of_lt (L.send_ge _ _) hs
    exact mem_image.mpr ⟨a, (before_eq_iff.mp eq a hl).mp ha, (L.send_prefix eq hl).symm⟩
  exact before_eq_iff.mpr fun s hs ↦ ⟨imp x z same s hs, imp z x same.symm s hs⟩

end Layout
end
end HandoffThreshold

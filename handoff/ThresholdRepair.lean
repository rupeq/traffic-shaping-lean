import ThresholdPolicy

/-! A repair specific to one deletion. The assignment on U never changes.
If the missing tick is needed, stop padding from that tick on. Offline we
can drop all padding in this case. -/
namespace HandoffThreshold.Layout
open Finset
noncomputable section
variable (L : Layout) {online : Bool}

/-- Padding retained in the event of a conflict. -/
def kept (t : L.Seed online) : Finset ℕ :=
  if online then before L.U (L.tick t) else ∅

theorem kept_sub (t : L.Seed online) : L.kept t ⊆ L.U := by
  unfold kept
  split
  · exact filter_subset _ _
  · exact empty_subset _

theorem kept_cap (hn : 0 < L.n) (hh : L.m ≤ L.h) (t : L.Seed online) :
    (L.kept t).card + L.m ≤ L.B₀ - 1 := by
  unfold kept
  split
  next hon =>
    obtain ⟨sub, size, res⟩ := schedule_spec (L.deleted hh t)
    have pre : before L.U (L.tick t) ⊆ before (L.deleted hh t).val (L.H - L.m) := by
      intro a ha
      obtain ⟨hu, lt⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨lt.ne, hu⟩, lt.trans (L.tick_early hh t hon)⟩
    exact (Nat.add_le_add_right (card_le_card pre) _).trans
      (L.prefix_budget (L.H_ge hh) sub size.le (res hon))
  next => simpa using L.reduced_ge hn hh

def repair (x : Input L.H L.m) (t : L.Seed online) : Finset ℕ :=
  if L.tick t ∈ L.realTicks x then L.kept t ∪ L.realTicks x else L.U.erase (L.tick t)

theorem repair_sub (x : Input L.H L.m) (t : L.Seed online) : L.repair x t ⊆ L.U := by
  unfold repair
  split
  · exact union_subset (L.kept_sub t) (L.real_sub x)
  · exact erase_subset _ _

theorem repair_assignment (x : Input L.H L.m) (t : L.Seed online) :
    Assigns L.D x.val (L.repair x t) (L.send x.val) := by
  unfold repair
  split
  · exact (L.assignment x).restrict_calendar subset_union_right
  next h => exact (L.assignment x).erase h

theorem repair_cap (hn : 0 < L.n) (hh : L.m ≤ L.h) (x : Input L.H L.m)
    (t : L.Seed online) : (L.repair x t).card ≤ L.B₀ - 1 := by
  unfold repair
  split
  · exact (card_union_le _ _).trans
      ((Nat.add_le_add_left (L.real_card x) _).trans (L.kept_cap hn hh t))
  · exact (schedule_spec (L.deleted hh t)).2.1.le

theorem repair_idle (t : L.Seed online) :
    L.repair (idle L.H L.m) t = L.U.erase (L.tick t) := by
  simp [repair, realTicks, idle]

/-- At every slot strictly before the chosen tick the online rule just follows U. -/
theorem repair_early (x : Input L.H L.m) (t : L.Seed true) {r : ℕ}
    (hr : r ≤ L.tick t) : before (L.repair x t) r = before L.U r := by
  apply before_eq_iff.mpr
  intro a ha
  have lt := ha.trans_le hr
  refine ⟨fun h ↦ L.repair_sub x t h, fun h ↦ ?_⟩
  unfold repair
  split
  · exact mem_union_left _ (mem_filter.mpr ⟨h, lt⟩ : a ∈ before L.U (L.tick t))
  · exact mem_erase.mpr ⟨lt.ne, h⟩

theorem repair_prefix {x u : Input L.H L.m} {r : ℕ}
    (same : before x.val r = before u.val r) (t : L.Seed true) :
    before (L.repair x t) r = before (L.repair u t) r := by
  rcases le_or_gt r (L.tick t) with hr|hr
  · rw [L.repair_early x t hr, L.repair_early u t hr]
  · have eq := before_eq_iff.mp (L.real_prefix same)
    apply before_eq_iff.mpr
    intro a ha
    simp only [repair, eq _ hr, apply_ite (fun s : Finset ℕ ↦ a ∈ s),
      mem_union, eq _ ha]

/-- A fixed seed and input determine both the output and all report identities. -/
def repaired (x : Input L.H L.m) (t : L.Seed online) : Calendar L.H :=
  ⟨L.repair x t, mem_powerset.mpr ((L.repair_sub x t).trans L.U_bound)⟩

theorem repaired_safe (x : Input L.H L.m) (t : L.Seed online)
    (safe : L.tick t ∉ L.realTicks x) : L.repaired x t = L.repaired (idle L.H L.m) t := by
  apply Subtype.ext
  exact (if_neg safe).trans (L.repair_idle t).symm

end
end HandoffThreshold.Layout

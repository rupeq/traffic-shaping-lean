import Tests
namespace Handoff
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- At equality it is enough to optimize a single calendar. No distribution
on the private inputs enters the service or privacy hypotheses. -/
theorem optimal_at_equality {P : X → Y → ℝ} {Q size : Y → ℝ} {z : Y} {δ B : ℝ}
    (qpos : ∀ y, 0 ≤ Q y) (qprob : ∑ y, Q y = 1)
    (empty : Q z = δ) (structure_eq : ∀ y, y ≠ z → 0 < Q y → size y = B)
    (prob : ∀ x, ∑ y, P x y = 1) (active : ∀ x, P x z = 0)
    (priv : ∀ x, tv (P x) Q ≤ δ)
    {serves : X → Y → Prop} (service : ∀ x y, 0 < P x y → serves x y)
    {j : X → ℝ} (count : ∀ x y, serves x y → j x ≤ size y)
    {π : X → ℝ} (weights : ∀ x, 0 ≤ π x)
    {wait : X → Y → ℝ} (hw : ∀ x y, 0 ≤ wait x y)
    {opt : ℝ} (best : ∀ y, size y = B → (∀ x, serves x y) →
       opt ≤ ∑ x, π x * wait x y) :
    (∀ y, 0 < core Q z y → size y = B ∧ ∀ x, serves x y) ∧
    (∀ x, tv (P x) Q = δ) ∧ (∀ x u, tv (P x) (P u) ≤ δ) ∧
    (∀ x, (1-δ)*B + j x*δ ≤ mean (P x) size) ∧
    (1-δ)*opt ≤ ∑ x, π x * mean (P x) (wait x) := by
  obtain ⟨dom,univS,exactTV,pairTV⟩ := shared_universal qprob empty active priv service
  have hc : ∀ y, 0 ≤ core Q z y := by
    intro y
    unfold core
    split
    · exact le_rfl
    · exact qpos y
  have sz : ∀ y, 0 < core Q z y → size y = B := by
    intro y h
    by_cases hz : y=z
    · simp [core,hz] at h
    · exact structure_eq y hz (by simpa [core,hz] using h)
  have mass := core_mass qprob empty
  exact ⟨fun y h => ⟨sz y h,univS y h⟩,exactTV,pairTV,
    fun x => transmission_bound (dom x) hc mass (prob x) sz
      (fun y hy => count x y (service x y hy)),
    workload_bound dom hc mass weights hw (fun y h => best y (sz y h) (univS y h))⟩

/- Pick a minimizing calendar from the finite set of universal B-tick
calendars. An explicit witness of nonemptiness suffices. -/
omit [DecidableEq Y] in
theorem choose_calendar (size : Y → ℝ) (B : ℝ) (serves : X → Y → Prop)
    (π : X → ℝ) (w : X → Y → ℝ) (ex : ∃ y, size y = B ∧ ∀ x, serves x y) :
    ∃ u, size u = B ∧ (∀ x, serves x u) ∧
      ∀ y, size y = B → (∀ x, serves x y) →
        (∑ x, π x * w x u) ≤ ∑ x, π x * w x y := by
  classical
  let S := univ.filter (fun y => size y = B ∧ ∀ x, serves x y)
  obtain ⟨y,h⟩ := ex
  have hs : S.Nonempty := ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨u,hu,low⟩ := exists_min_image S (fun u => ∑ x, π x * w x u) hs
  obtain ⟨h1,h2⟩ := (mem_filter.mp hu).2
  exact ⟨u,h1,h2,fun t ht ha => low t (mem_filter.mpr ⟨mem_univ _,ht,ha⟩)⟩

end
end Handoff

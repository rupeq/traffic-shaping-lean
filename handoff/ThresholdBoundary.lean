import ThresholdBridge

/-! The boundary cases mentioned at the end of Section III-A. -/
namespace HandoffThreshold
open Finset Handoff
open scoped Classical
noncomputable section

variable {H m D B : ℕ} {d : ℝ}

def firstBurst (hm : m ≤ H) : FullInput H m :=
  ⟨⟨range m, mem_filter.mpr ⟨mem_powerset.mpr (range_mono hm), (card_range _).le⟩⟩, card_range _⟩

theorem Mechanism.needs_m (hm : m ≤ H) (M : Mechanism H m B D) : m ≤ B := by
  let x := firstBurst hm
  obtain ⟨y, hy⟩ : ∃ y, 0 < M.law x.val y := by
    by_contra! h
    have le := sum_nonpos (s := univ) (fun y _ ↦ h y)
    rw [(M.prob x.val).2] at le
    exact one_pos.not_ge le
  obtain ⟨cap, f, hf⟩ := M.hard x.val y hy
  have sub : x.val.val.image f ⊆ y.val := image_subset_iff.mpr fun a ha ↦ (hf.2 a ha).1
  have le := (card_le_card sub).trans cap
  rwa [card_image_iff.mpr hf.1, x.property] at le

/-- With no full block the reduced cap cannot support a full input. -/
theorem sectionIIIA_no_full_block (hm1 : 1 ≤ m) (hm : m ≤ H) (short : H < D + m) :
    perfectBudget H m D - 1 < m ∧ IsEmpty (Mechanism H m (perfectBudget H m D - 1) D) := by
  have h : perfectBudget H m D - 1 < m := by
    simp only [perfectBudget, Nat.div_eq_of_lt short, Nat.mod_eq_of_lt short, min_eq_left hm,
      zero_mul, zero_add]
    omega
  exact ⟨h, ⟨fun M ↦ h.not_ge (M.needs_m hm)⟩⟩

def immediatePolicy (hm : m ≤ B) (online : Bool) : Policy H m B D online Unit where
  weights _ := 1
  prob := ⟨fun _ ↦ zero_le_one, by simp⟩
  out x _ := ⟨x.val, mem_powerset.mpr (input_bound x).1⟩
  send _ _ := id
  cap x _ := (input_bound x).2.trans hm
  serve _ _ := ⟨Set.injOn_id _, fun a ha ↦ ⟨ha, le_rfl, Nat.le_add_right _ _⟩⟩
  causal _ _ _ _ same _ := ⟨same, fun _ _ _ ↦ rfl⟩

theorem immediate_upper (hm : m ≤ B) (online : Bool) : Implemented H m D B online 1 := by
  let P := immediatePolicy (H := H) (D := D) hm online
  refine ⟨Unit, inferInstance, P, fun x ↦ ?_⟩
  exact sub_le_self _ (sum_nonneg fun y _ ↦ le_min
    ((P.mechanism.prob x).1 y) ((P.mechanism.prob _).1 y))

/-- With zero delay the first m arrivals must use all first m slots.
A disjoint terminal reserve rules this out below 2m. -/
theorem zero_delay_miss (sep : 2 * m ≤ H) (low : B < 2 * m)
    (y : Schedule H m B true) : ¬ Serves 0 (range m) y.val := by
  obtain ⟨_, size, res⟩ := schedule_spec y
  rintro ⟨f, hf⟩
  have sub : range m ⊆ y.val := by
    intro a ha
    obtain ⟨mem, lo, hi⟩ := hf.2 a ha
    rwa [show f a = a by omega] at mem
  have sep' : Disjoint (range m) (reserve H m) := by
    apply disjoint_left.mpr
    intro a h₁ h₂
    have := mem_range.mp h₁
    have := (mem_Ico.mp h₂).1
    omega
  have le := (card_le_card (union_subset sub (res rfl))).trans size.le
  rw [card_union_of_disjoint sep', card_range, reserve, Nat.card_Ico] at le
  omega

theorem zero_delay_game_lower (sep : 2 * m ≤ H) (low : B < 2 * m)
    (g : Game H m 0 B true d) : 1 ≤ d := by
  have h := obstruction _ (N := 1) (by decide)
    (fun _ ↦ firstBurst (m := m) (H := H) (by omega))
    (fun y ↦ ⟨0, zero_delay_miss sep low y⟩) g
  simpa using h

theorem zero_delay_endpoint (hm1 : 1 ≤ m) (hm : m ≤ B) (sep : 2 * m ≤ H)
    (low : B < 2 * m) : Endpoint H m 0 B true 1 := by
  have hb : B ≤ H := low.le.trans sep
  have imp : Implemented H m 0 B true 1 := immediate_upper hm true
  have event : ∀ {c d : ℝ}, AchievableEvent H m 0 B true c d → 1 ≤ d :=
    fun h ↦ zero_delay_game_lower sep low (h.game hm1 hm hb)
  refine ⟨⟨(imp.achievable.relax (le_refl 1)).game hm1 hm hb,
    fun _ g ↦ zero_delay_game_lower sep low g⟩, ⟨imp, ?_⟩, ⟨imp.achievable, ?_⟩,
    fun _ hc ↦ ⟨imp.achievable.relax hc, fun _ h ↦ event h⟩⟩
  · exact fun _ h ↦ event ((Implemented.achievable h).relax (le_refl 1))
  · exact fun _ h ↦ event (Achievable.relax h (le_refl 1))

theorem sectionIIIA_short_example : Endpoint 4 2 0 3 true 1 :=
  zero_delay_endpoint (by decide) (by decide) (by decide) (by decide)

end
end HandoffThreshold

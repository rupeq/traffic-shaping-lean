import ThresholdJump

/-! Completing the actual idle law and expressing the optimum as a coverage guarantee. -/
namespace HandoffThreshold
open Finset Handoff
open scoped Classical
noncomputable section
variable {H m D B : ℕ} {online : Bool} {c d : ℝ}

theorem Serves.extend {x y z : Finset ℕ} (h : Serves D x y) (sub : y ⊆ z) :
    Serves D x z := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.1, fun a ha ↦ ⟨sub (hf.2 a ha).1, (hf.2 a ha).2⟩⟩

/-- Fill unused capacity. In the causal case keep the entire prefix and
add the whole reserve before adding any further ticks. -/
theorem complete_calendar (hb : B ≤ H) {y : Finset ℕ} (hy : y ⊆ range H) (cap : y.card ≤ B)
    (pre : online = true → (before y (H - m)).card + m ≤ B) :
    ∃ z : Schedule H m B online, y ⊆ z.val := by
  let R := if online then reserve H m else ∅
  have sub : R ⊆ range H := by
    unfold R
    split
    · exact fun _ ha ↦ mem_range.mpr (mem_Ico.mp ha).2
    · exact empty_subset _
  have small : (y ∪ R).card ≤ B := by
    unfold R
    split
    next hon =>
      have h : y ∪ reserve H m ⊆ before y (H - m) ∪ reserve H m := by
        apply union_subset _ subset_union_right
        intro a ha
        rcases lt_or_ge a (H - m) with hl|hl
        · exact mem_union_left _ (mem_filter.mpr ⟨ha, hl⟩)
        · exact mem_union_right _ (mem_Ico.mpr ⟨hl, mem_range.mp (hy ha)⟩)
      have hr : (reserve H m).card ≤ m := by rw [reserve, Nat.card_Ico]; omega
      exact (card_le_card h).trans ((card_union_le _ _).trans
        ((Nat.add_le_add_left hr _).trans (pre hon)))
    next => simpa using cap
  obtain ⟨z, incl, bound, size⟩ := exists_subsuperset_card_eq (union_subset hy sub) small
    (by simpa using hb)
  refine ⟨⟨z, mem_filter.mpr ⟨mem_powerset.mpr bound, size, ?_⟩⟩, subset_union_left.trans incl⟩
  intro hon
  have hr : R ⊆ z := subset_union_right.trans incl
  simpa only [R, if_pos hon] using hr

namespace Layout
variable (L : Layout)

/-- The two index sets enumerate exactly the advertised deletion pools. -/
theorem tick_pools (hh : L.m ≤ L.h) :
    univ.image (L.tick (online := false)) = L.U ∧
      univ.image (L.tick (online := true)) = L.U \ reserve L.H L.m := by
  constructor
  · apply eq_of_subset_of_card_le (image_subset_iff.mpr fun t _ ↦ L.tick_mem hh t)
    rw [card_image_of_injective _ (L.tick_inj hh false), L.U_card, L.B₀_eq hh]
    simp [Fintype.card_prod, N]
  · apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      intro t _
      exact mem_sdiff.mpr ⟨L.tick_mem hh t,
        fun h ↦ (L.tick_early hh t rfl).not_ge (mem_Ico.mp h).1⟩
    rw [card_image_of_injective _ (L.tick_inj hh true), card_sdiff_of_subset L.U_reserve,
      L.U_card, L.reserve_card (L.H_ge hh), L.B₀_eq hh, Nat.succ_mul]
    simp [Fintype.card_prod, N]

/-- The policy outputs exactly the game draw on silence for each seed. -/
theorem idle_draw (hn : 0 < L.n) (hh : L.m ≤ L.h) (t : L.Seed online) :
    ((L.deletionPolicy hn hh online).out (idle L.H L.m) t).val = (L.deleted hh t).val :=
  L.repair_idle t

/-- Only calendars of positive mass need to be extended. The map can be
defined arbitrarily on the other atoms. -/
theorem complete_idle (hm : L.m ≤ B) (hb : B ≤ L.H) {M : Mechanism L.H L.m B L.D}
    (con : online = true → Consistent M) :
    ∃ f : Calendar L.H → Schedule L.H L.m B online,
      ∀ y, 0 < M.law (idle L.H L.m) y → y.val ⊆ (f y).val := by
  suffices ∀ y : Calendar L.H, ∃ z : Schedule L.H L.m B online,
      0 < M.law (idle L.H L.m) y → y.val ⊆ z.val from Classical.axiomOfChoice this
  intro y
  by_cases hy : 0 < M.law (idle L.H L.m) y
  · obtain ⟨z, sub⟩ := complete_calendar (online := online) hb (mem_powerset.mp y.property)
      (M.hard _ _ hy).1 (fun hon ↦ L.idle_prefix (hm.trans hb) (con hon) hy)
    exact ⟨z, fun _ ↦ sub⟩
  · obtain ⟨z, _⟩ := complete_calendar (m := L.m) (online := online) hb (empty_subset _)
      (by simp) (fun _ ↦ by simpa [before] using hm)
    exact ⟨z, fun h ↦ (hy h).elim⟩

theorem game_of_law (hm : L.m ≤ B) (hb : B ≤ L.H)
    (ach : AchievableEvent L.H L.m L.D B online c d) : Game L.H L.m L.D B online d := by
  obtain ⟨M, con, priv⟩ := ach
  obtain ⟨f, incl⟩ := L.complete_idle hm hb con
  have hp := M.prob (idle L.H L.m)
  have hq := push_prob hp f
  apply (game_iff_all (hm.trans hb)).mpr
  refine ⟨_, hq.1, hq.2, fun x ↦ ?_⟩
  apply le_trans _ (priv.miss_cap x)
  unfold loss
  rw [← sum_filter, push_event]
  apply sum_le_sum
  intro y _
  rcases (hp.1 y).eq_or_lt with he|hl
  · simp [← he]
  · by_cases hs : Serves L.D x.val y.val
    · simp [hs, hs.extend (incl y hl)]
    · rw [if_pos hs]
      split
      · exact le_rfl
      · exact hl.le

end Layout

/-- The actual idle law implies the exact-size game bound even away from the endpoint. -/
theorem AchievableEvent.game (hm1 : 1 ≤ m) (hm : m ≤ B) (hb : B ≤ H)
    (ach : AchievableEvent H m D B online c d) : Game H m D B online d := by
  have h := (geometry H m D hm1).game_of_law (online := online) (d := d) (c := c) hm
  rw [geometry_H] at h
  exact h hb ach

def coverage (D : ℕ) (p : Schedule H m B online → ℝ) (x : FullInput H m) :=
  ∑ y ∈ univ.filter (fun y : Schedule H m B online ↦ Serves D x.val.val y.val), p y

def Guaranteed (H m D B : ℕ) (online : Bool) (v : ℝ) :=
  ∃ p : Schedule H m B online → ℝ, Probability p ∧ ∀ x : FullInput H m, v ≤ coverage D p x

theorem loss_eq_uncovered {p : Schedule H m B online → ℝ} (hp : Probability p)
    (x : FullInput H m) : loss (fun (u : FullInput H m) (y : Schedule H m B online) ↦
      ¬ Serves D u.val.val y.val) p x = 1 - coverage D p x := by
  rw [eq_sub_iff_add_eq, loss, coverage, sum_filter, ← sum_add_distrib, ← hp.2]
  apply sum_congr rfl
  intro y _
  by_cases hs : Serves D x.val.val y.val <;> simp [hs]

theorem game_iff_coverage : Game H m D B online d ↔ Guaranteed H m D B online (1 - d) := by
  constructor
  · rintro ⟨p, nn, mass, bound⟩
    refine ⟨p, ⟨nn, mass⟩, fun x ↦ ?_⟩
    have h := bound x
    rw [loss_eq_uncovered ⟨nn, mass⟩] at h
    linarith
  · rintro ⟨p, hp, bound⟩
    refine ⟨p, hp.1, hp.2, fun x ↦ ?_⟩
    rw [loss_eq_uncovered hp]
    linarith [bound x]

theorem Endpoint.best_coverage (ep : Endpoint H m D B online d) :
    IsGreatest {v : ℝ | Guaranteed H m D B online v} (1 - d) := by
  refine ⟨game_iff_coverage.mp ep.game.1, ?_⟩
  intro v hv
  have h : Game H m D B online (1 - v) := game_iff_coverage.mpr (by
    rw [sub_sub_cancel]
    exact hv)
  linarith [ep.game_iff.mp h]

end
end HandoffThreshold

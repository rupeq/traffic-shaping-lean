import ThresholdUniversal

/-! Exact-size calendars in the two coverage games of Section II-B.
The same game value applies to testing all smaller inputs as well. -/
namespace HandoffThreshold
open Finset Handoff
open scoped Classical
noncomputable section

abbrev Schedule (H m B : ℕ) (online : Bool) :=
  ↥((range H).powerset.filter fun y ↦
    y.card = B ∧ (online = true → reserve H m ⊆ y))

abbrev FullInput (H m : ℕ) := {x : Input H m // x.val.card = m}

def Game (H m D B : ℕ) (online : Bool) (d : ℝ) :=
  possible (fun (x : FullInput H m) (y : Schedule H m B online) ↦
    ¬ Serves D x.val.val y.val) d

def GameAll (H m D B : ℕ) (online : Bool) (d : ℝ) :=
  possible (fun (x : Input H m) (y : Schedule H m B online) ↦ ¬ Serves D x.val y.val) d

variable {H m D B : ℕ} {online : Bool} {d : ℝ}

theorem schedule_spec (y : Schedule H m B online) :
    y.val ⊆ range H ∧ y.val.card = B ∧ (online = true → reserve H m ⊆ y.val) := by
  simpa only [mem_filter, mem_powerset] using y.property

theorem Serves.subset {x x' y : Finset ℕ} (h : Serves D x' y) (sub : x ⊆ x') :
    Serves D x y := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.1.mono sub, fun a ha ↦ hf.2 a (sub ha)⟩

theorem game_iff_all (hm : m ≤ H) : Game H m D B online d ↔ GameAll H m D B online d := by
  constructor
  · rintro ⟨p, hp, mass, cap⟩
    refine ⟨p, hp, mass, fun x ↦ ?_⟩
    obtain ⟨u, hxu, hu, he⟩ := exists_subsuperset_card_eq (input_bound x).1
      (input_bound x).2 (by simpa using hm)
    let z : FullInput H m := ⟨⟨u, mem_filter.mpr ⟨mem_powerset.mpr hu, he.le⟩⟩, he⟩
    apply le_trans _ (cap z)
    apply sum_le_sum
    intro y _
    change (if ¬ Serves D x.val y.val then p y else 0) ≤
      if ¬ Serves D u y.val then p y else 0
    by_cases h : Serves D u y.val
    · simp [h, h.subset hxu]
    · rw [if_pos h]
      split
      · exact le_rfl
      · exact hp y
  · rintro ⟨p, hp, mass, cap⟩
    exact ⟨p, hp, mass, fun x ↦ cap x.val⟩

namespace Layout
variable (L : Layout)

/-- Number of blocks with selectable deletions when the last part has at least m slots. -/
def N (online : Bool) := if online then L.n else L.n + 1

abbrev Seed (online : Bool) := Fin (L.N online) × Fin L.m

def tick {online : Bool} (t : L.Seed online) := L.first t.1 + t.2.val

theorem N_pos (hn : 0 < L.n) (online : Bool) : 0 < L.N online := by
  unfold N
  split <;> omega

theorem seed_le (t : L.Seed online) : t.1.val ≤ L.n := by
  have ht := t.1.isLt
  unfold N at ht
  split at ht <;> omega

theorem tick_tail (hh : L.m ≤ L.h) (t : L.Seed online) :
    L.tick t ∈ L.tail t.1 := by
  have hw : L.m ≤ L.width t.1 := by
    unfold width
    split
    · unfold period
      omega
    · exact hh
  rw [tail, mem_Ico]
  unfold tick first stop
  omega

theorem tick_mem (hh : L.m ≤ L.h) (t : L.Seed online) : L.tick t ∈ L.U :=
  L.mem_U.mpr ⟨_, L.seed_le t, L.tick_tail hh t⟩

theorem tick_inj (hh : L.m ≤ L.h) (online : Bool) :
    Function.Injective (L.tick (online := online)) := by
  intro t u he
  have hi : t.1 = u.1 := by
    by_contra hn
    have d := L.intervals_disjoint (show t.1.val ≠ u.1.val from fun e ↦ hn (Fin.ext e))
    have ht := L.tail_sub _ (L.tick_tail hh t)
    rw [he] at ht
    exact disjoint_left.mp d ht (L.tail_sub _ (L.tick_tail hh u))
  unfold tick at he
  rw [hi] at he
  exact Prod.ext hi (Fin.ext (Nat.add_left_cancel he))

theorem tick_early (hh : L.m ≤ L.h) (t : L.Seed online) (hon : online = true) :
    L.tick t < L.H - L.m := by
  have h₁ := (mem_Ico.mp (L.tick_tail hh t)).2
  have h₂ : t.1.val < L.n := by simpa [N, hon] using t.1.isLt
  have h₃ := L.stop_le h₂
  unfold H
  omega

theorem B₀_eq (hh : L.m ≤ L.h) : L.B₀ = (L.n + 1) * L.m := by
  rw [B₀, min_eq_left hh, Nat.succ_mul]

theorem H_ge (hh : L.m ≤ L.h) : L.m ≤ L.H := by unfold H; omega

theorem reduced_ge (hn : 0 < L.n) (hh : L.m ≤ L.h) : L.m ≤ L.B₀ - 1 := by
  have hp := Nat.mul_pos hn L.pos
  unfold B₀
  omega

theorem reduced_lt (hh : L.m ≤ L.h) : L.B₀ - 1 < L.B₀ := by
  rw [L.B₀_eq hh]
  exact Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _) L.pos) (by decide)

def deleted (hh : L.m ≤ L.h) (t : L.Seed online) :
    Schedule L.H L.m (L.B₀ - 1) online :=
  ⟨L.U.erase (L.tick t), by
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans L.U_bound), ?_, ?_⟩
    · rw [card_erase_of_mem (L.tick_mem hh t), L.U_card]
    · intro hon s hs
      exact mem_erase.mpr ⟨(lt_of_lt_of_le (L.tick_early hh t hon) (mem_Ico.mp hs).1).ne',
        L.U_reserve hs⟩⟩

theorem game_lower (hm : L.m ≤ L.H) (hb : B < L.B₀)
    (game : Game L.H L.m L.D B online d) : 1 / (L.tests : ℝ) ≤ d := by
  apply obstruction _ (L.tests_pos hm)
    (fun i ↦ L.burst i (by have := L.tests_le; omega)) _ ((game_iff_all hm).mp game)
  intro y
  obtain ⟨hy, hc, _⟩ := schedule_spec y
  exact L.offline_miss hy (hc.trans_lt hb)

theorem game_causal_lower (hn : 0 < L.n) (hh : L.m ≤ L.h) (hb : B < L.B₀)
    (game : Game L.H L.m L.D B true d) : 1 / (L.n : ℝ) ≤ d := by
  apply obstruction _ hn (fun i ↦ L.burst i i.isLt.le) _ ((game_iff_all (L.H_ge hh)).mp game)
  intro y
  obtain ⟨hy, hc, res⟩ := schedule_spec y
  exact L.causal_miss hh hy ((L.prefix_budget (L.H_ge hh) hy hc.le (res rfl)).trans_lt hb)

theorem game_upper (hn : 0 < L.n) (hh : L.m ≤ L.h) (online : Bool) :
    Game L.H L.m L.D (L.B₀ - 1) online (1 / (L.N online : ℝ)) := by
  apply (game_iff_all (L.H_ge hh)).mpr
  exact deletion_from_assignments (L.N_pos hn online) L.pos L.tick (L.tick_inj hh online)
    (L.deleted hh) Subtype.val L.U (fun _ ↦ rfl) L.universal

theorem tests_eq (hh : L.m ≤ L.h) : L.tests = L.n + 1 := by
  simp [tests, ne_of_gt (L.pos.trans_le hh)]

theorem game_endpoint (hn : 0 < L.n) (hh : L.m ≤ L.h) (online : Bool) :
    IsLeast {d : ℝ | Game L.H L.m L.D (L.B₀ - 1) online d} (1 / (L.N online : ℝ)) := by
  refine ⟨L.game_upper hn hh online, ?_⟩
  intro d hd
  cases online
  · simpa [N, L.tests_eq hh] using L.game_lower (L.H_ge hh) (L.reduced_lt hh) hd
  · exact L.game_causal_lower hn hh (L.reduced_lt hh) hd

end Layout
end
end HandoffThreshold

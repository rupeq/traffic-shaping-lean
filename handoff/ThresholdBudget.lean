import ThresholdAttainment

/-! The perfect budget and the strict no-saving region, including short remainders. -/
namespace HandoffThreshold
open Finset Handoff
open scoped Classical
noncomputable section

namespace Layout
variable (L : Layout)

/-- Always use U, including on the empty input. -/
def perfectPolicy (online : Bool) : Policy L.H L.m L.B₀ L.D online Unit where
  weights _ := 1
  prob := ⟨fun _ ↦ zero_le_one, by simp⟩
  out _ _ := ⟨L.U, mem_powerset.mpr L.U_bound⟩
  send x _ := L.send x.val
  cap _ _ := L.U_card.le
  serve x _ := L.assignment x
  causal _ _ _ _ same _ := ⟨rfl, fun a _ ha ↦ L.send_prefix same ((L.send_ge _ a).trans_lt ha)⟩

theorem perfect_implemented (online : Bool) {d : ℝ} (hd : 0 ≤ d) :
    Implemented L.H L.m L.D L.B₀ online d := by
  refine ⟨Unit, inferInstance, L.perfectPolicy online, fun x ↦ ?_⟩
  let M := (L.perfectPolicy online).mechanism
  change tv (M.law x) (M.law x) ≤ d
  simpa only [tv, min_self, (M.prob x).2, sub_self] using hd

theorem B₀_ge (hm : L.m ≤ L.H) : L.m ≤ L.B₀ := by
  rw [← L.U_card, ← L.reserve_card hm]
  exact card_le_card L.U_reserve

end Layout

def perfectBudget (H m D : ℕ) := H / (D + m) * m + min m (H % (D + m))

def testBlockCount (H m D : ℕ) := H / (D + m) + if H % (D + m) = 0 then 0 else 1

def geometry (H m D : ℕ) (hm1 : 1 ≤ m) : Layout :=
  ⟨H / (D + m), D, m, H % (D + m), hm1, Nat.mod_lt _ (by omega)⟩

variable {H m D B : ℕ} {online : Bool} {c d : ℝ}

theorem geometry_H (hm1 : 1 ≤ m) : (geometry H m D hm1).H = H := by
  change H / (D + m) * (D + m) + H % (D + m) = H
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem budget_bounds (hm1 : 1 ≤ m) (hm : m ≤ H) :
    m ≤ perfectBudget H m D ∧ perfectBudget H m D ≤ H := by
  let L := geometry H m D hm1
  have he : L.H = H := geometry_H hm1
  exact ⟨L.B₀_ge (he.symm ▸ hm), L.B₀_le.trans he.le⟩

theorem perfect_attained (hm1 : 1 ≤ m) (hd : 0 ≤ d) (online : Bool) :
    Implemented H m D (perfectBudget H m D) online d := by
  have hp := (geometry H m D hm1).perfect_implemented online hd
  rw [geometry_H] at hp
  exact hp

theorem block_lower (hm1 : 1 ≤ m) (hm : m ≤ H) (hb : B < perfectBudget H m D)
    (ach : AchievableEvent H m D B online c d) : 1 / (testBlockCount H m D : ℝ) ≤ d := by
  apply (geometry H m D hm1).event_lower (B := B) (online := online) (c := c) _ hb
  · rw [geometry_H]
    exact ach
  · rw [geometry_H]
    exact hm

/-- Admissible caps meeting the TV target, with an explicit finite-seed implementation. -/
def Caps (H m D : ℕ) (online : Bool) (d : ℝ) (B : ℕ) :=
  m ≤ B ∧ B ≤ H ∧ Implemented H m D B online d

theorem caps_perfect (hm1 : 1 ≤ m) (hm : m ≤ H) (hd : 0 ≤ d) (online : Bool) :
    Caps H m D online d (perfectBudget H m D) :=
  ⟨(budget_bounds hm1 hm).1, (budget_bounds hm1 hm).2, perfect_attained hm1 hd online⟩

theorem caps_exist (hm1 : 1 ≤ m) (hm : m ≤ H) (hd : 0 ≤ d) (online : Bool) :
    ∃ B, Caps H m D online d B := ⟨_, caps_perfect hm1 hm hd online⟩

def minimumBudget (H m D : ℕ) (online : Bool) (d : ℝ)
    (hm1 : 1 ≤ m) (hm : m ≤ H) (hd : 0 ≤ d) :=
  Nat.find (caps_exist (D := D) hm1 hm hd online)

def noncausalBudget (H m D : ℕ) (d : ℝ) (hm1 : 1 ≤ m) (hm : m ≤ H)
    (hd : 0 ≤ d) (_hd1 : d ≤ 1) := minimumBudget H m D false d hm1 hm hd

def causalBudget (H m D : ℕ) (d : ℝ) (hm1 : 1 ≤ m) (hm : m ≤ H)
    (hd : 0 ≤ d) (_hd1 : d ≤ 1) := minimumBudget H m D true d hm1 hm hd

theorem minimum_spec (hm1 : 1 ≤ m) (hm : m ≤ H) (hd : 0 ≤ d) (online : Bool) :
    IsLeast {B | Caps H m D online d B} (minimumBudget H m D online d hm1 hm hd) :=
  ⟨Nat.find_spec (caps_exist hm1 hm hd online),
    fun _ hb ↦ Nat.find_min' (caps_exist hm1 hm hd online) hb⟩

theorem strict_budget (hm1 : 1 ≤ m) (hm : m ≤ H) (hd : 0 ≤ d)
    (small : d < 1 / (testBlockCount H m D : ℝ)) (online : Bool) :
    minimumBudget H m D online d hm1 hm hd = perfectBudget H m D := by
  have least := minimum_spec (D := D) hm1 hm hd online
  refine le_antisymm (least.2 (caps_perfect hm1 hm hd online)) (le_of_not_gt fun hb ↦ ?_)
  exact small.not_ge (block_lower hm1 hm hb (least.1.2.2.achievable.relax (le_refl 1)))

end
end HandoffThreshold

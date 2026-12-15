import ThresholdBudget

/-! Equivalent feasibility criteria at the reduced cap and a sharp test for saving a start. -/
namespace HandoffThreshold
noncomputable section

variable {H m D B n h : ℕ} {online : Bool} {d e c : ℝ}

theorem Implemented.mono (hd : Implemented H m D B online d) (he : d ≤ e) :
    Implemented H m D B online e := by
  obtain ⟨Ω, inst, P, priv⟩ := hd
  exact ⟨Ω, inst, P, fun x ↦ (priv x).trans he⟩

theorem Game.mono (hd : Game H m D B online d) (he : d ≤ e) :
    Game H m D B online e := by
  obtain ⟨p, hp, mass, bound⟩ := hd
  exact ⟨p, hp, mass, fun x ↦ (bound x).trans he⟩

/-- All four minima include attainment. The law formulation imposes prefix
consistency for the causal case. The policy gives a causal service witness as well. -/
structure Endpoint (H m D B : ℕ) (online : Bool) (d : ℝ) : Prop where
  game : IsLeast {δ : ℝ | Game H m D B online δ} d
  policy : IsLeast {δ : ℝ | Implemented H m D B online δ} d
  tv : IsLeast {δ : ℝ | Achievable H m D B online δ} d
  events : ∀ c : ℝ, 1 ≤ c → IsLeast {δ : ℝ | AchievableEvent H m D B online c δ} d

namespace Endpoint

variable (ep : Endpoint H m D B online d)
include ep

theorem game_iff : Game H m D B online e ↔ d ≤ e :=
  ⟨fun h ↦ ep.game.2 h, fun h ↦ Game.mono ep.game.1 h⟩

theorem policy_iff : Implemented H m D B online e ↔ d ≤ e :=
  ⟨fun h ↦ ep.policy.2 h, fun h ↦ Implemented.mono ep.policy.1 h⟩

theorem tv_iff : Achievable H m D B online e ↔ d ≤ e :=
  ⟨fun h ↦ ep.tv.2 h, fun h ↦ (ep.policy_iff.mpr h).achievable⟩

theorem events_iff (hc : 1 ≤ c) : AchievableEvent H m D B online c e ↔ d ≤ e :=
  ⟨fun h ↦ (ep.events c hc).2 h, fun h ↦ (ep.tv_iff.mpr h).relax hc⟩

theorem game_iff_policy : Game H m D B online e ↔ Implemented H m D B online e :=
  ep.game_iff.trans ep.policy_iff.symm

end Endpoint

namespace Layout
variable (L : Layout)

theorem endpoint (hn : 0 < L.n) (hh : L.m ≤ L.h) (online : Bool) :
    Endpoint L.H L.m L.D (L.B₀ - 1) online (1 / (L.N online : ℝ)) :=
  ⟨L.game_endpoint hn hh online, L.implemented_endpoint hn hh online,
    L.tv_endpoint hn hh online, fun _ hc ↦ L.event_endpoint hn hh online hc⟩

theorem savings_iff (hn : 0 < L.n) (hh : L.m ≤ L.h) (online : Bool) (hd : 0 ≤ d) :
    minimumBudget L.H L.m L.D online d L.pos (L.H_ge hh) hd < L.B₀ ↔
      1 / (L.N online : ℝ) ≤ d := by
  have least := minimum_spec (D := L.D) L.pos (L.H_ge hh) hd online
  constructor
  · intro hb
    exact L.below_perfect hn hh hb (least.1.2.2.achievable.relax (le_refl 1))
  · intro h
    have cap : Caps L.H L.m L.D online d (L.B₀ - 1) :=
      ⟨L.reduced_ge hn hh, (Nat.sub_le _ _).trans L.B₀_le,
        (L.implemented_upper hn hh online).mono h⟩
    exact (least.2 cap).trans_lt (L.reduced_lt hh)

end Layout

theorem geometry_blocks (hm1 : 1 ≤ m) (hH : H = n * (D + m) + h) (hhL : h < D + m) :
    geometry H m D hm1 = ⟨n, D, m, h, hm1, hhL⟩ := by
  have div : H / (D + m) = n := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]
      omega
  have rem : H % (D + m) = h := by
    have e := Nat.div_add_mod H (D + m)
    rw [div, Nat.mul_comm] at e
    omega
  simp [geometry, div, rem]

theorem sectionIIIA_perfect_budget (hm1 : 1 ≤ m)
    (hH : H = n * (D + m) + h) (hh0 : m ≤ h) (hhL : h < D + m) :
    perfectBudget H m D = (n + 1) * m := by
  change (geometry H m D hm1).B₀ = _
  rw [geometry_blocks hm1 hH hhL]
  exact Layout.B₀_eq _ hh0

end
end HandoffThreshold

import ThresholdBoundary
import Mathlib.Analysis.Complex.Exponential

/-! Section III-A. All statements use concrete finite calendars. The lower
bounds apply to arbitrary output laws, and upper bounds give policies with
finite private randomness and an explicit assignment on every run. -/
namespace HandoffThreshold
noncomputable section

def Private {H m B D : ℕ} (M : Mechanism H m B D) (ε δ : ℝ) :=
  Relaxed M (Real.exp ε) δ

theorem sectionIIIA_strict_threshold
    {H m D : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ H) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδsmall : δ < 1 / (testBlockCount H m D : ℝ)) :
    noncausalBudget H m D δ hm1 hm hδ0 hδ1 = perfectBudget H m D ∧
      causalBudget H m D δ hm1 hm hδ0 hδ1 = perfectBudget H m D :=
  ⟨strict_budget hm1 hm hδ0 hδsmall false, strict_budget hm1 hm hδ0 hδsmall true⟩

theorem sectionIIIA_offline_endpoint_lower
    {H m D : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ H)
    {M : Mechanism H m (perfectBudget H m D - 1) D}
    {ε δ : ℝ} (hprivacy : Private M ε δ)
    (hB : 1 ≤ perfectBudget H m D) :
    (1 : ℝ) / testBlockCount H m D ≤ δ :=
  block_lower hm1 hm (online := false) (c := Real.exp ε) (Nat.sub_lt hB (by decide))
    ⟨M, by simp, hprivacy⟩

theorem sectionIIIA_offline_budget_jump
    {H m D : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ H) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδsmall : δ < 1 / (testBlockCount H m D : ℝ)) :
    perfectBudget H m D ≤ noncausalBudget H m D δ hm1 hm hδ0 hδ1 :=
  (sectionIIIA_strict_threshold hm1 hm δ hδ0 hδ1 hδsmall).1.ge

theorem sectionIIIA_block_count
    {H m D n h : ℕ} (hm1 : 1 ≤ m)
    (hH : H = n * (D + m) + h)
    (hh0 : m ≤ h) (hhL : h < D + m) :
    testBlockCount H m D = n + 1 := by
  change (geometry H m D hm1).tests = _
  rw [geometry_blocks hm1 hH hhL]
  exact Layout.tests_eq _ hh0

theorem sectionIIIA_strict_threshold_block_form
    {H m D n h : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ H)
    (hH : H = n * (D + m) + h)
    (hh0 : m ≤ h) (hhL : h < D + m) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδsmall : δ < 1 / (n + 1 : ℝ)) :
    noncausalBudget H m D δ hm1 hm hδ0 hδ1 = perfectBudget H m D ∧
      causalBudget H m D δ hm1 hm hδ0 hδ1 = perfectBudget H m D := by
  apply sectionIIIA_strict_threshold hm1 hm δ hδ0 hδ1
  simpa only [sectionIIIA_block_count hm1 hH hh0 hhL, Nat.cast_add, Nat.cast_one] using hδsmall

variable {H m D n h B : ℕ} {ε δ : ℝ}

/-- In the block regime this strengthens the causal obstruction for every B below B₀. -/
theorem sectionIIIA_causal_lower (hm1 : 1 ≤ m) (hn : 1 ≤ n)
    (hH : H = n * (D + m) + h) (hh0 : m ≤ h) (hhL : h < D + m)
    (hb : B < perfectBudget H m D) {M : Mechanism H m B D}
    (con : Consistent M) (priv : Private M ε δ) :
    1 / (n : ℝ) ≤ δ := by
  rw [sectionIIIA_perfect_budget hm1 hH hh0 hhL] at hb
  subst H
  let L : Layout := ⟨n, D, m, h, hm1, hhL⟩
  apply L.event_causal_lower (B := B) (c := Real.exp ε) hn hh0
  · rw [L.B₀_eq hh0]
    exact hb
  · exact ⟨M, fun _ ↦ con, priv⟩

/-- Exact minima for both coverage games, finite-seed policies, output laws and
two-sided event privacy, at one start below perfect privacy. -/
theorem sectionIIIA_endpoints (hm1 : 1 ≤ m) (hn : 1 ≤ n)
    (hH : H = n * (D + m) + h) (hh0 : m ≤ h) (hhL : h < D + m) :
    Endpoint H m D ((n + 1) * m - 1) false (1 / (n + 1 : ℝ)) ∧
      Endpoint H m D ((n + 1) * m - 1) true (1 / (n : ℝ)) := by
  subst H
  let L : Layout := ⟨n, D, m, h, hm1, hhL⟩
  have off := L.endpoint hn hh0 false
  have on := L.endpoint hn hh0 true
  rw [L.B₀_eq hh0] at off on
  change Endpoint _ _ _ _ false (1 / (↑(n + 1) : ℝ)) at off
  rw [Nat.cast_add, Nat.cast_one] at off
  exact ⟨off, on⟩

/-- Section III-A in the paper's TV notation, with the budget expressed using H. -/
theorem sectionIIIA_endpoint (hm1 : 1 ≤ m) (hn : 1 ≤ n)
    (hH : H = n * (D + m) + h) (hh0 : m ≤ h) (hhL : h < D + m) :
    IsLeast {d : ℝ | Achievable H m D (perfectBudget H m D - 1) false d}
        (1 / (n + 1 : ℝ)) ∧
      IsLeast {d : ℝ | Achievable H m D (perfectBudget H m D - 1) true d}
        (1 / (n : ℝ)) := by
  rw [sectionIIIA_perfect_budget hm1 hH hh0 hhL]
  obtain ⟨off, on⟩ := sectionIIIA_endpoints hm1 hn hH hh0 hhL
  exact ⟨off.tv, on.tv⟩

theorem sectionIIIA_event_endpoint (hm1 : 1 ≤ m) (hn : 1 ≤ n)
    (hH : H = n * (D + m) + h) (hh0 : m ≤ h) (hhL : h < D + m) (hε : 0 ≤ ε) :
    IsLeast {d : ℝ | AchievableEvent H m D ((n + 1) * m - 1) false (Real.exp ε) d}
        (1 / (n + 1 : ℝ)) ∧
      IsLeast {d : ℝ | AchievableEvent H m D ((n + 1) * m - 1) true (Real.exp ε) d}
        (1 / (n : ℝ)) := by
  obtain ⟨off, on⟩ := sectionIIIA_endpoints hm1 hn hH hh0 hhL
  have hc := Real.one_le_exp_iff.mpr hε
  exact ⟨off.events _ hc, on.events _ hc⟩

/-- A start can be saved exactly at or above the corresponding endpoint. -/
theorem sectionIIIA_budget_jump (hm1 : 1 ≤ m) (hm : m ≤ H) (hn : 1 ≤ n)
    (hH : H = n * (D + m) + h) (hh0 : m ≤ h) (hhL : h < D + m)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (noncausalBudget H m D δ hm1 hm hδ0 hδ1 < perfectBudget H m D ↔ 1 / (n + 1 : ℝ) ≤ δ) ∧
      (causalBudget H m D δ hm1 hm hδ0 hδ1 < perfectBudget H m D ↔ 1 / (n : ℝ) ≤ δ) := by
  rw [sectionIIIA_perfect_budget hm1 hH hh0 hhL]
  subst H
  let L : Layout := ⟨n, D, m, h, hm1, hhL⟩
  have off := L.savings_iff hn hh0 false hδ0
  have on := L.savings_iff hn hh0 true hδ0
  rw [L.B₀_eq hh0] at off on
  rw [show L.N false = n + 1 from rfl, Nat.cast_add, Nat.cast_one] at off
  exact ⟨off, on⟩

/-- Specialization by arithmetic only, without enumerating the powerset of 32 slots. -/
theorem sectionIIIA_32 :
    Endpoint 32 2 8 7 false (1 / 4) ∧ Endpoint 32 2 8 7 true (1 / 3) := by
  have ep := sectionIIIA_endpoints (m := 2) (n := 3) (D := 8) (H := 32) (h := 2)
    (by decide) (by decide) rfl (by decide) (by decide)
  rw [show (↑(3 : ℕ) + 1 : ℝ) = 4 by norm_num, show (↑(3 : ℕ) : ℝ) = 3 by norm_num] at ep
  exact ep

theorem sectionIIIA_one_full_block (hm1 : 1 ≤ m) (hH : H = D + m + h)
    (hh0 : m ≤ h) (hhL : h < D + m) :
    Endpoint H m D (2 * m - 1) true 1 := by
  have on := (sectionIIIA_endpoints (n := 1) hm1 le_rfl
    (by simpa only [one_mul] using hH : H = 1 * (D + m) + h) hh0 hhL).2
  simpa only [Nat.cast_one, div_one] using on

end
end HandoffThreshold

#print axioms Handoff.obstruction
#print axioms Handoff.deletion
#print axioms HandoffThreshold.budget_miss
#print axioms HandoffThreshold.terminal_budget
#print axioms HandoffThreshold.deletion_from_assignments
#print axioms HandoffThreshold.Layout.assignment
#print axioms HandoffThreshold.Layout.tick_pools
#print axioms HandoffThreshold.Layout.idle_draw
#print axioms HandoffThreshold.Layout.idle_prefix
#print axioms HandoffThreshold.Layout.game_endpoint
#print axioms HandoffThreshold.Layout.deletion_private
#print axioms HandoffThreshold.tv_abs
#print axioms HandoffThreshold.tv_iff_events
#print axioms HandoffThreshold.AchievableEvent.game
#print axioms HandoffThreshold.Endpoint.game_iff_policy
#print axioms HandoffThreshold.Endpoint.best_coverage
#print axioms HandoffThreshold.sectionIIIA_strict_threshold
#print axioms HandoffThreshold.sectionIIIA_offline_endpoint_lower
#print axioms HandoffThreshold.sectionIIIA_offline_budget_jump
#print axioms HandoffThreshold.sectionIIIA_block_count
#print axioms HandoffThreshold.sectionIIIA_strict_threshold_block_form
#print axioms HandoffThreshold.sectionIIIA_causal_lower
#print axioms HandoffThreshold.sectionIIIA_endpoints
#print axioms HandoffThreshold.sectionIIIA_endpoint
#print axioms HandoffThreshold.sectionIIIA_event_endpoint
#print axioms HandoffThreshold.sectionIIIA_budget_jump
#print axioms HandoffThreshold.sectionIIIA_32
#print axioms HandoffThreshold.sectionIIIA_no_full_block
#print axioms HandoffThreshold.sectionIIIA_one_full_block
#print axioms HandoffThreshold.sectionIIIA_short_example

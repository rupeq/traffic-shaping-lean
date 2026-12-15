import ThresholdGame
import ThresholdLaws

/-! Output laws, implementable rules, and the lower bounds for the actual idle law. -/
namespace HandoffThreshold
open Finset Handoff
open scoped Classical
noncomputable section

/-- All schedules in the support meet the hard cap and admit service.
In particular, no completion to an exact-size law is assumed. -/
structure Mechanism (H m B D : ℕ) where
  law : Input H m → Calendar H → ℝ
  prob : ∀ x, Probability (law x)
  hard : ∀ x y, 0 < law x y → y.val.card ≤ B ∧ Serves D x.val y.val

variable {H m B D : ℕ} {online : Bool} {c d : ℝ}

def prefixEvent (H r : ℕ) (z : Finset ℕ) :=
  (univ : Finset (Calendar H)).filter fun y ↦ before y.val r = z

def Consistent (M : Mechanism H m B D) : Prop :=
  ∀ (x u : Input H m) (r : ℕ), before x.val r = before u.val r → ∀ z,
    (∑ y ∈ prefixEvent H r z, M.law x y) = ∑ y ∈ prefixEvent H r z, M.law u y

def TVPrivate (M : Mechanism H m B D) (d : ℝ) : Prop :=
  ∀ x, tv (M.law x) (M.law (idle H m)) ≤ d

def Relaxed (M : Mechanism H m B D) (c d : ℝ) : Prop :=
  ∀ x, EventPrivate (M.law x) (M.law (idle H m)) c d

def Achievable (H m D B : ℕ) (online : Bool) (d : ℝ) : Prop :=
  ∃ M : Mechanism H m B D, (online = true → Consistent M) ∧ TVPrivate M d

def AchievableEvent (H m D B : ℕ) (online : Bool) (c d : ℝ) : Prop :=
  ∃ M : Mechanism H m B D, (online = true → Consistent M) ∧ Relaxed M c d

theorem TVPrivate.relax {M : Mechanism H m B D} (h : TVPrivate M d) (hc : 1 ≤ c) :
    Relaxed M c d :=
  fun x ↦ tv_event_private (M.prob x) (M.prob _) hc (h x)

theorem Achievable.relax (h : Achievable H m D B online d) (hc : 1 ≤ c) :
    AchievableEvent H m D B online c d := by
  obtain ⟨M, con, priv⟩ := h
  exact ⟨M, con, priv.relax hc⟩

/-- A deterministic rule given a finite independent private seed. Output
prefixes and the identity of each report served so far are causal, when required. -/
structure Policy (H m B D : ℕ) (online : Bool) (Ω : Type) [Fintype Ω] where
  weights : Ω → ℝ
  prob : Probability weights
  out : Input H m → Ω → Calendar H
  send : Input H m → Ω → ℕ → ℕ
  cap : ∀ x t, (out x t).val.card ≤ B
  serve : ∀ x t, Assigns D x.val (out x t).val (send x t)
  causal : online = true → ∀ x u r, before x.val r = before u.val r → ∀ t,
    before (out x t).val r = before (out u t).val r ∧
      ∀ a ∈ x.val, send x t a < r → send x t a = send u t a

namespace Policy
variable {Ω : Type} [Fintype Ω] (P : Policy H m B D online Ω)

def mechanism : Mechanism H m B D where
  law x := push P.weights (P.out x)
  prob x := push_prob P.prob (P.out x)
  hard x y hy := by
    obtain ⟨t, rfl⟩ := push_witness hy
    exact ⟨P.cap x t, _, P.serve x t⟩

theorem consistent (hon : online = true) : Consistent P.mechanism := by
  intro x u r same z
  change (∑ y ∈ prefixEvent H r z, push P.weights (P.out x) y) =
    ∑ y ∈ prefixEvent H r z, push P.weights (P.out u) y
  rw [push_event, push_event]
  exact sum_congr rfl fun t _ ↦ by
    simp [prefixEvent, (P.causal hon x u r same t).1]

end Policy

def Implemented (H m D B : ℕ) (online : Bool) (d : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (P : Policy H m B D online Ω), TVPrivate P.mechanism d

theorem Implemented.achievable (h : Implemented H m D B online d) :
    Achievable H m D B online d := by
  obtain ⟨Ω, inst, P, priv⟩ := h
  exact ⟨P.mechanism, P.consistent, priv⟩

/-- A positive prefix on one row occurs on every row sharing the same history. -/
theorem Consistent.transfer {M : Mechanism H m B D} (hc : Consistent M)
    {x u : Input H m} {r : ℕ} (same : before x.val r = before u.val r)
    {y : Calendar H} (hy : 0 < M.law x y) :
    ∃ z, 0 < M.law u z ∧ before z.val r = before y.val r := by
  let E := prefixEvent H r (before y.val r)
  have he : 0 < ∑ v ∈ E, M.law x v :=
    sum_pos' (fun v _ ↦ (M.prob x).1 v) ⟨y, by simp [E, prefixEvent], hy⟩
  rw [hc x u r same] at he
  by_contra! h
  exact he.not_ge (sum_nonpos fun v hv ↦ le_of_not_gt fun hpos ↦
    h v hpos (mem_filter.mp hv).2)

theorem Relaxed.miss_cap {M : Mechanism H m B D} (priv : Relaxed M c d) (x : Input H m) :
    loss (fun (u : Input H m) (y : Calendar H) ↦ ¬ Serves D u.val y.val)
      (M.law (idle H m)) x ≤ d :=
  forbidden (M.prob x) (priv x) _ (fun y hy bad ↦ bad (M.hard x y hy).2)

namespace Layout
variable (L : Layout)

/-- This applies directly to the possibly unpadded idle law. -/
theorem idle_prefix (hm : L.m ≤ L.H) {M : Mechanism L.H L.m B L.D}
    (con : Consistent M) {y : Calendar L.H} (hy : 0 < M.law (idle L.H L.m) y) :
    (before y.val (L.H - L.m)).card + L.m ≤ B := by
  have same : before (idle L.H L.m).val (L.H - L.m) =
      before L.terminal.val (L.H - L.m) := by
    apply before_eq_iff.mpr
    intro a ha
    simp [idle, terminal, reserve, ha.not_ge]
  obtain ⟨z, hz, eq⟩ := con.transfer same hy
  obtain ⟨cap, service⟩ := M.hard _ _ hz
  rw [← eq]
  exact (terminal_budget hm (mem_powerset.mp z.property) cap service).2

theorem event_lower (hm : L.m ≤ L.H) (hb : B < L.B₀)
    (ach : AchievableEvent L.H L.m L.D B online c d) : 1 / (L.tests : ℝ) ≤ d := by
  obtain ⟨M, _, priv⟩ := ach
  refine supported_obstruction (L.tests_pos hm)
    (fun i ↦ L.burst i (by have := L.tests_le; omega))
    (fun x (y : Calendar L.H) ↦ ¬ Serves L.D x.val y.val)
    (M.prob (idle L.H L.m)) (priv.miss_cap) ?_
  intro y hy
  exact L.offline_miss (mem_powerset.mp y.property) ((M.hard _ _ hy).1.trans_lt hb)

theorem event_causal_lower (hn : 0 < L.n) (hh : L.m ≤ L.h) (hb : B < L.B₀)
    (ach : AchievableEvent L.H L.m L.D B true c d) : 1 / (L.n : ℝ) ≤ d := by
  obtain ⟨M, con, priv⟩ := ach
  refine supported_obstruction hn (fun i ↦ L.burst i i.isLt.le)
    (fun x (y : Calendar L.H) ↦ ¬ Serves L.D x.val y.val)
    (M.prob (idle L.H L.m)) (priv.miss_cap) ?_
  intro y hy
  exact L.causal_miss hh (mem_powerset.mp y.property)
    ((L.idle_prefix (L.H_ge hh) (con rfl) hy).trans_lt hb)

theorem below_perfect (hn : 0 < L.n) (hh : L.m ≤ L.h) (hb : B < L.B₀)
    (ach : AchievableEvent L.H L.m L.D B online c d) : 1 / (L.N online : ℝ) ≤ d := by
  cases online
  · simpa [N, L.tests_eq hh] using L.event_lower (L.H_ge hh) hb ach
  · exact L.event_causal_lower hn hh hb ach

end Layout
end
end HandoffThreshold

import ReserveActions

/-!
# Terminal reserve (Theorem 1 in paper.tex)

This file specializes the supplied proofs of A. Dereviago (TrafficShaping.MainTheorem,
InputReduction and their imports). It states the game in terms of actual event masses
and packages both classes of senders, including a common optimizer for all ε ≥ 0.
-/

namespace ToNReserve
open TrafficShaping
open Finset
noncomputable section

variable {H m B D : ℕ} {S : Type} [Fintype S] {online : Bool}

/-! ## The two privacy requirements on active inputs -/

/-- The observer sees the whole set of starts. Assignments and seeds remain hidden. -/
def TVLimit (M : Mechanism H m B D) (δ : ℝ) : Prop :=
  ∀ x : Input H m, x.val ≠ ∅ →
    (∑ y : Trace H, |(M.law x).val y - (M.law (emptyInput H m)).val y|) / 2 ≤ δ

/-- Both directions for every subset of the finite output alphabet. -/
def EventLimit (ε : ℝ) (M : Mechanism H m B D) (δ : ℝ) : Prop :=
  ∀ x : Input H m, x.val ≠ ∅ → ∀ E : Finset (Trace H),
    (M.law x).mass E ≤ Real.exp ε * (M.law (emptyInput H m)).mass E + δ ∧
    (M.law (emptyInput H m)).mass E ≤ Real.exp ε * (M.law x).mass E + δ

theorem events_iff_private (M : Mechanism H m B D) (ε δ : ℝ) :
    EventLimit ε M δ ↔ Private M ε δ := Iff.rfl

/-- Agreement also with the baseline overlap convention. -/
theorem tv_eq_overlap (p q : Law S) : p.tv q = Handoff.tv p.val q.val :=
  (Handoff.tv_half_sum p.total q.total).symm

theorem tv_iff_zero (M : Mechanism H m B D) (δ : ℝ) :
    TVLimit M δ ↔ EventLimit 0 M δ := by
  constructor
  · intro h x hx
    exact (Law.privatePair_zero_iff_tv (M.law x) (M.law (emptyInput H m)) δ).mpr (h x hx)
  · intro h x hx
    exact (Law.privatePair_zero_iff_tv (M.law x) (M.law (emptyInput H m)) δ).mp (h x hx)

theorem tv_iff_all_events (M : Mechanism H m B D) (δ : ℝ) :
    TVLimit M δ ↔ ∀ ε : ℝ, 0 ≤ ε → EventLimit ε M δ := by
  constructor
  · intro h ε hε x hx
    exact Law.privatePair_of_tv (M.law x) (M.law (emptyInput H m)) hε (h x hx)
  · intro h
    exact (tv_iff_zero M δ).mpr (h 0 le_rfl)

/-! ## The covering problem -/

/-- Minimum of q(F_x) on inputs with exactly m arrivals. -/
def fullMinimum (hm : m ≤ H) (D : ℕ) (base : S → Trace H) (q : Law S) : ℝ := by
  letI : Nonempty (FullInput H m) := ⟨terminalFullInput hm⟩
  exact univ.inf' univ_nonempty
    (fun z : FullInput H m ↦ q.mass (feasibleScheduleEvent (D := D) base z))

theorem minimum_isLeast (hm : m ≤ H) (D : ℕ) (base : S → Trace H) (q : Law S) :
    IsLeast (Set.range fun z : FullInput H m ↦
      q.mass (feasibleScheduleEvent (D := D) base z)) (fullMinimum hm D base q) := by
  let : Nonempty (FullInput H m) := ⟨terminalFullInput hm⟩
  let f := fun z : FullInput H m ↦ q.mass (feasibleScheduleEvent (D := D) base z)
  obtain ⟨z, hz, hmin⟩ := exists_min_image univ f univ_nonempty
  constructor
  · exact ⟨z, le_antisymm (le_inf' univ_nonempty f hmin) (inf'_le f hz)⟩
  · rintro _ ⟨u, rfl⟩
    exact inf'_le f (mem_univ u)

theorem minimum_eq_worst (hm : m ≤ H) [Nonempty (FullInput H m)]
    (D : ℕ) (base : S → Trace H) (q : Law S) :
    fullMinimum hm D base q = worst (coverageMatrix (m := m) (D := D) base) q := by
  exact congrArg (fun f : FullInput H m → ℝ ↦ univ.inf' univ_nonempty f)
    (funext fun z ↦ (coverageMatrix_eq_mass (D := D) base q z).symm)

/-- Every law has the same minimum on all active inputs and on the full rows. -/
theorem active_minimum (hm1 : 1 ≤ m) (hm : m ≤ H) (D : ℕ) (base : S → Trace H)
    (q : Law S) :
    activeRowMinimum (D := D) hm1 hm q base = fullMinimum hm D base q := by
  let : Nonempty (FullInput H m) := ⟨terminalFullInput hm⟩
  rw [activeRowMinimum_eq_worst, minimum_eq_worst]

theorem test_full_rows (hm1 : 1 ≤ m) (hm : m ≤ H) (D : ℕ) (base : S → Trace H)
    (q : Law S) (v : ℝ) :
    (∀ x : Input H m, x.val ≠ ∅ → v ≤ q.mass (inputScheduleEvent (D := D) base x)) ↔
      v ≤ fullMinimum hm D base q := by
  let : Nonempty (FullInput H m) := ⟨terminalFullInput hm⟩
  rw [full_row_reduction hm1 hm, minimum_eq_worst]
  constructor
  · intro h
    exact le_inf' univ_nonempty (coverage (coverageMatrix (D := D) base) q) (fun z _ ↦ h z)
  · intro h z
    exact h.trans (inf'_le _ (mem_univ z))

/-- The supremum over the simplex is an attained maximum of the finite minima. -/
theorem coverage_maximum (hm : m ≤ H) [Nonempty (FullInput H m)] [Nonempty S]
    (D : ℕ) (base : S → Trace H) :
    IsGreatest (Set.range (fullMinimum hm D base))
      (value (coverageMatrix (m := m) (D := D) base)) := by
  obtain ⟨q, hq⟩ := value_attained (coverageMatrix (m := m) (D := D) base)
  refine ⟨⟨q, (minimum_eq_worst hm D base q).trans hq⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  rw [minimum_eq_worst]
  exact worst_le_value _ p

/-! ## What can be inferred about the original idle law -/

variable {M : Mechanism H m B D} {ε δ : ℝ}

/-- Equation (forbidden) for every nonempty input, including smaller rows. -/
theorem forbidden (hp : EventLimit ε M δ) (x : Input H m) (hx : x.val ≠ ∅) :
    (M.law (emptyInput H m)).mass (inputFeasibleEvent (D := D) x)ᶜ ≤ δ := by
  have hpriv : Private M ε δ := hp
  apply Law.forbidden_event _ _ (hpriv x hx)
  apply Law.mass_zero_of_support
  intro y hy
  simpa [inputFeasibleEvent] using M.feasible x y hy

/-- Equation (prefix) pointwise on the positive support. Compare silence with
the input that fills the terminal interval. -/
theorem idle_prefix (hmb : m ≤ B) (hB : B ≤ H) (hc : Causal M) (y : Trace H)
    (hy : 0 < (M.law (emptyInput H m)).val y) :
    (tracePrefix (H - m) y).card ≤ B - m := by
  have hm := hmb.trans hB
  let z : Input H m := ⟨terminal H m, (terminal_card hm).le⟩
  have hin : tracePrefix (H - m) (emptyInput H m).val = tracePrefix (H - m) z.val := by
    ext t
    simp [emptyInput, z]
  have h := (M.law (emptyInput H m)).map_pos_of_pos (tracePrefix (H - m)) y hy
  rw [hc _ (Nat.sub_le H m) _ _ hin] at h
  obtain ⟨w, hw, he⟩ := (M.law z).exists_of_map_pos _ _ h
  rw [← he]
  exact prefix_card_le_sub_of_terminal_feasible hm hmb (M.cap z w hw) (M.feasible z w hw)

/-- A single completion map suffices for all rows. Only its values on the support matter. -/
def Completion [DecidableEq S] (M : Mechanism H m B D) (hm : m ≤ H) (base : S → Trace H)
    (δ : ℝ) : Prop :=
  ∃ fill : Trace H → S,
    (∀ y, 0 < (M.law (emptyInput H m)).val y → y ⊆ base (fill y)) ∧
    1 - δ ≤ fullMinimum hm D base ((M.law (emptyInput H m)).map fill)

private theorem complete [DecidableEq S] [Nonempty S] (hm1 : 1 ≤ m) (hm : m ≤ H)
    (hp : EventLimit ε M δ) (base : S → Trace H)
    (hex : ∀ y, 0 < (M.law (emptyInput H m)).val y → ∃ s, y ⊆ base s) :
    Completion M hm base δ := by
  let Q := M.law (emptyInput H m)
  have h : ∀ y, ∃ s, 0 < Q.val y → y ⊆ base s := by
    intro y
    by_cases hy : 0 < Q.val y
    · obtain ⟨s, hs⟩ := hex y hy
      exact ⟨s, fun _ ↦ hs⟩
    · exact ⟨Classical.arbitrary S, fun hpos ↦ (hy hpos).elim⟩
  choose fill hf using h
  refine ⟨fill, hf, (test_full_rows hm1 hm D base (Q.map fill) (1 - δ)).mp ?_⟩
  intro x hx
  have hb := forbidden hp x hx
  rw [Law.mass_compl] at hb
  have hcov : 1 - δ ≤ Q.mass (inputFeasibleEvent (D := D) x) := by
    unfold Q
    linarith
  apply hcov.trans
  apply Law.mass_map_ge
  intro y hy hmem
  have hfeas : Feasible D x.val y := by simpa [inputFeasibleEvent] using hmem
  simpa [inputScheduleEvent] using hfeas.mono_output (hf y hy)

theorem offline_completion (hm1 : 1 ≤ m) (hmb : m ≤ B) (hB : B ≤ H)
    (hp : EventLimit ε M δ) :
    Completion M (hmb.trans hB) (fun s : OffSchedule H B ↦ s.val) δ := by
  let : Nonempty (OffSchedule H B) := exists_offSchedule H B hB
  apply complete hm1 (hmb.trans hB) hp
  intro y hy
  exact ⟨saturateOff y (M.cap _ y hy) hB, saturateOff_subset y (M.cap _ y hy) hB⟩

theorem causal_completion (hm1 : 1 ≤ m) (hmb : m ≤ B) (hB : B ≤ H)
    (hc : Causal M) (hp : EventLimit ε M δ) :
    Completion M (hmb.trans hB) (fun s : OnSchedule H m B ↦ s.val) δ := by
  have hm := hmb.trans hB
  let : Nonempty (OnSchedule H m B) := exists_onSchedule hm hmb hB
  apply complete hm1 hm hp
  intro y hy
  have ha := idle_prefix hmb hB hc y hy
  exact ⟨saturateOn hm hmb hB y ha, saturateOn_subset hm hmb hB y ha⟩

/-! ## Repair and exact TV for arbitrary calendar laws -/

structure Repaired (online : Bool) (base : S → Trace H) (q : Law S)
    (M : Mechanism H m B D) : Prop where
  implementation : Implements online M q
  idle : M.law (emptyInput H m) = q.map base
  variation : ∀ x, (M.law x).tv (M.law (emptyInput H m)) =
    1 - q.mass (inputScheduleEvent (D := D) base x)

theorem offline_repair (hmb : m ≤ B) (D : ℕ) (q : Law (OffSchedule H B)) :
    Repaired false Subtype.val q (offMechanism (D := D) hmb q) := by
  refine ⟨offline_implementation hmb q, ?_, ?_⟩
  · exact repairMechanism_empty q Subtype.val (offRepair (D := D))
      offRepair_feasible (offRepair_cap hmb) offRepair_fixes
  · exact repairMechanism_tv q Subtype.val (offRepair (D := D))
      offRepair_feasible (offRepair_cap hmb) offRepair_fixes

theorem causal_repair (hm : m ≤ H) (hH : 0 < H) (hmb : m ≤ B) (D : ℕ)
    (q : Law (OnSchedule H m B)) :
    Repaired true Subtype.val q (onMechanism (D := D) hm hH hmb q) := by
  refine ⟨causal_implementation hm hH hmb q, ?_, onMechanism_tv hm hH hmb q⟩
  exact repairMechanism_empty q Subtype.val (onRepair (D := D))
    (onRepair_feasible hm hH) (onRepair_cap hm hmb) onRepair_fixes

/-- For the repaired law the worst TV bound is sharp for this particular draw law. -/
theorem Repaired.tv_iff {M : Mechanism H m B D} {base : S → Trace H} {q : Law S}
    (hr : Repaired online base q M) (hm1 : 1 ≤ m) (hm : m ≤ H) (δ : ℝ) :
    TVLimit M δ ↔ 1 - fullMinimum hm D base q ≤ δ := by
  have h := test_full_rows hm1 hm D base q (1 - δ)
  constructor
  · intro ht
    have hc := h.mp fun x hx ↦ by
      have hv : (M.law x).tv (M.law (emptyInput H m)) ≤ δ := ht x hx
      rw [hr.variation] at hv
      linarith
    linarith
  · intro hd x hx
    change (M.law x).tv (M.law (emptyInput H m)) ≤ δ
    rw [hr.variation]
    have hc := h.mpr (by linarith) x hx
    linarith

/-! ## Exact minima in the two sender classes -/

def losses (A : Mechanism H m B D → Prop)
    (test : Mechanism H m B D → ℝ → Prop) : Set ℝ :=
  {δ | 0 ≤ δ ∧ δ ≤ 1 ∧ ∃ M, A M ∧ test M δ}

structure Minima (H m B D : ℕ) (A : Mechanism H m B D → Prop) (δ : ℝ) : Prop where
  tv : IsLeast (losses A TVLimit) δ
  events : ∀ ε : ℝ, 0 ≤ ε → IsLeast (losses A (EventLimit ε)) δ

private theorem minima_of_events (A : Mechanism H m B D → Prop) (δ : ℝ)
    (h : ∀ ε : ℝ, 0 ≤ ε → IsLeast (losses A (EventLimit ε)) δ) :
    Minima H m B D A δ := by
  refine ⟨?_, h⟩
  have he : (TVLimit : Mechanism H m B D → ℝ → Prop) = EventLimit 0 :=
    funext fun M ↦ funext fun d ↦ propext (tv_iff_zero M d)
  rw [he]
  exact h 0 le_rfl

/-- Select the author's game value for the class in question. -/
def gameValue (D : ℕ) (online : Bool) (hmb : m ≤ B) (hB : B ≤ H) : ℝ :=
  if online then onGameValue H m B D (hmb.trans hB) hmb hB
  else offGameValue H m B D (hmb.trans hB) hB

/-- Reuse both least-element theorems for arbitrary feasible output laws. -/
theorem law_minima (hm1 : 1 ≤ m) (hmb : m ≤ B) (hB : B ≤ H) (D : ℕ) (online : Bool) :
    Minima H m B D (Admissible online) (1 - gameValue D online hmb hB) := by
  apply minima_of_events
  intro ε hε
  cases online with
  | false =>
    have h := noncausal_optimum_isLeast (D := D) hm1 (hmb.trans hB) hmb hB ε hε
    obtain ⟨hl, hu, M, hp⟩ := h.1
    refine ⟨⟨hl, hu, M, by simp [Admissible], hp⟩, ?_⟩
    rintro δ ⟨h0, h1, N, _, hn⟩
    exact h.2 ⟨h0, h1, N, hn⟩
  | true =>
    have h := causal_optimum_isLeast (D := D) hm1 (hmb.trans hB) hmb hB ε hε
    obtain ⟨hl, hu, M, hc, hp⟩ := h.1
    refine ⟨⟨hl, hu, M, fun _ ↦ hc, hp⟩, ?_⟩
    rintro δ ⟨h0, h1, N, hN, hn⟩
    exact h.2 ⟨h0, h1, N, hN rfl, hn⟩

/-- Full statement of Theorem 1. The very same maximizing law and its implementation
witness the TV minimum and all the event minima. Both the operational class and the
larger law class have these least elements. -/
structure TerminalReserve (H m B D : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ H) (online : Bool)
    {S : Type} [Fintype S] (base : S → Trace H) (v : ℝ) : Prop where
  minimum : ∀ q : Law S, IsLeast (Set.range fun z : FullInput H m ↦
    q.mass (feasibleScheduleEvent (D := D) base z)) (fullMinimum hm D base q)
  reduction : ∀ q : Law S, activeRowMinimum (D := D) hm1 hm q base = fullMinimum hm D base q
  maximum : IsGreatest (Set.range (fullMinimum hm D base)) v
  laws : Minima H m B D (Admissible online) (1 - v)
  senders : Minima H m B D (Implementable online) (1 - v)
  attainment : ∃ q : Law S, fullMinimum hm D base q = v ∧
    ∃ M : Mechanism H m B D, Repaired online base q M ∧ TVLimit M (1 - v) ∧
      ∀ ε : ℝ, 0 ≤ ε → EventLimit ε M (1 - v)

private theorem assemble [Nonempty S] [Nonempty (FullInput H m)]
    (hm1 : 1 ≤ m) (hmb : m ≤ B) (hB : B ≤ H) (D : ℕ)
    (online : Bool) (base : S → Trace H)
    (hv : value (coverageMatrix (m := m) (D := D) base) = gameValue D online hmb hB)
    (repair : ∀ q : Law S, ∃ M : Mechanism H m B D, Repaired online base q M) :
    TerminalReserve H m B D hm1 (hmb.trans hB) online base (gameValue D online hmb hB) := by
  have hm := hmb.trans hB
  have hmax := coverage_maximum hm D base
  rw [hv] at hmax
  obtain ⟨q, hq⟩ := hmax.1
  obtain ⟨M, hr⟩ := repair q
  have ht : TVLimit M (1 - gameValue D online hmb hB) :=
    (hr.tv_iff hm1 hm _).mpr (by rw [hq])
  have he := (tv_iff_all_events _ _).mp ht
  have h := law_minima hm1 hmb hB D online
  refine ⟨minimum_isLeast hm D base, active_minimum hm1 hm D base, hmax, h, ?_,
    ⟨q, hq, M, hr, ht, he⟩⟩
  apply minima_of_events
  intro ε hε
  have hl := h.events ε hε
  refine ⟨⟨hl.1.1, hl.1.2.1, M, ⟨S, inferInstance, q, hr.implementation⟩, he ε hε⟩, ?_⟩
  rintro δ ⟨h0, h1, N, hi, hp⟩
  exact hl.2 ⟨h0, h1, N, implementable_admissible hi, hp⟩

/-- Theorem 1, offline. The simplex ranges over all and only B-tick calendars. -/
theorem theorem1_offline (hm1 : 1 ≤ m) (hmb : m ≤ B) (hB : B ≤ H) (D : ℕ) :
    TerminalReserve H m B D hm1 (hmb.trans hB) false (fun s : OffSchedule H B ↦ s.val)
      (offGameValue H m B D (hmb.trans hB) hB) := by
  let : Nonempty (FullInput H m) := ⟨terminalFullInput (hmb.trans hB)⟩
  let : Nonempty (OffSchedule H B) := exists_offSchedule H B hB
  exact assemble hm1 hmb hB D false (fun s : OffSchedule H B ↦ s.val) rfl
    (fun q ↦ ⟨_, offline_repair hmb D q⟩)

/-- Theorem 1, causal. The B-tick calendars must contain all slots from H-m to H-1. -/
theorem theorem1_causal (hm1 : 1 ≤ m) (hmb : m ≤ B) (hB : B ≤ H) (D : ℕ) :
    TerminalReserve H m B D hm1 (hmb.trans hB) true (fun s : OnSchedule H m B ↦ s.val)
      (onGameValue H m B D (hmb.trans hB) hmb hB) := by
  have hm := hmb.trans hB
  have hH : 0 < H := hm1.trans hm
  let : Nonempty (FullInput H m) := ⟨terminalFullInput hm⟩
  let : Nonempty (OnSchedule H m B) := exists_onSchedule hm hmb hB
  exact assemble hm1 hmb hB D true (fun s : OnSchedule H m B ↦ s.val) rfl
    (fun q ↦ ⟨_, causal_repair hm hH hmb D q⟩)

/-- Equation (game) for both classes at once. The two maximizing calendar laws
can be chosen before ε is specified. The two preceding theorems also identify
the achieving mechanisms, per-input TV, and optimality among general output laws. -/
theorem theorem1 (hm1 : 1 ≤ m) (hmb : m ≤ B) (hB : B ≤ H) (D : ℕ) :
    let offScore := fullMinimum (hmb.trans hB) D (fun s : OffSchedule H B ↦ s.val)
    let onScore := fullMinimum (hmb.trans hB) D (fun s : OnSchedule H m B ↦ s.val)
    let A : Mechanism H m B D → Prop := Implementable false
    let C : Mechanism H m B D → Prop := Implementable true
    ∃ (p : Law (OffSchedule H B)) (q : Law (OnSchedule H m B)),
      IsGreatest (Set.range offScore) (offScore p) ∧ IsGreatest (Set.range onScore) (onScore q) ∧
      IsLeast (losses A TVLimit) (1 - offScore p) ∧ IsLeast (losses C TVLimit) (1 - onScore q) ∧
      ∀ ε : ℝ, 0 ≤ ε →
        IsLeast (losses A (EventLimit ε)) (1 - offScore p) ∧
        IsLeast (losses C (EventLimit ε)) (1 - onScore q) := by
  have hoff := theorem1_offline hm1 hmb hB D
  have hon := theorem1_causal hm1 hmb hB D
  obtain ⟨p, hp, _⟩ := hoff.attainment
  obtain ⟨q, hq, _⟩ := hon.attainment
  dsimp only
  refine ⟨p, q, ?_⟩
  rw [hp, hq]
  exact ⟨hoff.maximum, hon.maximum, hoff.senders.tv, hon.senders.tv,
    fun ε hε ↦ ⟨hoff.senders.events ε hε, hon.senders.events ε hε⟩⟩

#print axioms events_iff_private
#print axioms tv_eq_overlap
#print axioms tv_iff_zero
#print axioms tv_iff_all_events
#print axioms minimum_isLeast
#print axioms minimum_eq_worst
#print axioms active_minimum
#print axioms test_full_rows
#print axioms coverage_maximum
#print axioms forbidden
#print axioms idle_prefix
#print axioms offline_completion
#print axioms causal_completion
#print axioms offline_repair
#print axioms causal_repair
#print axioms Repaired.tv_iff
#print axioms law_minima
#print axioms theorem1_offline
#print axioms theorem1_causal
#print axioms theorem1

end
end ToNReserve

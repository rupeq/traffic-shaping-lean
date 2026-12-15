import ThresholdRepair

/-! Uniform deletion as an actual private policy. Pointwise safety of the
fixed assignment suffices to bound TV, even if a different assignment
could also have worked after a conflict. -/
namespace HandoffThreshold
open Finset Handoff
noncomputable section

variable {N m : ℕ}

def deletionWeight (_ : Fin N × Fin m) : ℝ := 1 / ((N : ℝ) * m)

theorem deletion_prob (hn : 0 < N) (hm : 0 < m) :
    Probability (deletionWeight (N := N) (m := m)) := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨fun _ ↦ div_nonneg zero_le_one (mul_pos hn' hm').le, ?_⟩
  simp [deletionWeight, Fintype.card_prod]
  field_simp

theorem deletion_risk (hn : 0 < N) (hm : 0 < m) (tick : Fin N × Fin m → ℕ)
    (inj : Function.Injective tick) {x : Finset ℕ} (size : x.card ≤ m) (f : ℕ → ℕ) :
    (∑ t, if tick t ∈ x.image f then deletionWeight t else 0) ≤ 1 / (N : ℝ) := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hw : 0 ≤ 1 / ((N : ℝ) * m) := div_nonneg zero_le_one (mul_pos hn' hm').le
  calc
    _ = ((marked tick (x.image f)).card : ℝ) * (1 / ((N : ℝ) * m)) := by
      rw [← sum_filter]
      simp [deletionWeight, marked]
    _ ≤ (m : ℝ) * (1 / ((N : ℝ) * m)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast marked_small inj size f) hw
    _ = _ := by field_simp

namespace Layout
variable (L : Layout) {online : Bool} {c d : ℝ}

def deletionPolicy (hn : 0 < L.n) (hh : L.m ≤ L.h) (online : Bool) :
    Policy L.H L.m (L.B₀ - 1) L.D online (L.Seed online) where
  weights := deletionWeight
  prob := deletion_prob (L.N_pos hn online) L.pos
  out := L.repaired
  send x _ := L.send x.val
  cap := L.repair_cap hn hh
  serve := L.repair_assignment
  causal := by
    intro hon
    subst online
    intro x u r same t
    exact ⟨L.repair_prefix same t, fun a _ ha ↦
      L.send_prefix same ((L.send_ge _ a).trans_lt ha)⟩

theorem deletion_private (hn : 0 < L.n) (hh : L.m ≤ L.h) (online : Bool) :
    TVPrivate (L.deletionPolicy hn hh online).mechanism (1 / (L.N online : ℝ)) := by
  intro x
  exact push_tv (deletion_prob (L.N_pos hn online) L.pos)
    (L.repaired x) (L.repaired (idle L.H L.m)) (fun t ↦ L.tick t ∈ L.realTicks x)
    (L.repaired_safe x) (deletion_risk (L.N_pos hn online) L.pos L.tick
      (L.tick_inj hh online) (input_bound x).2 (L.send x.val))

theorem implemented_upper (hn : 0 < L.n) (hh : L.m ≤ L.h) (online : Bool) :
    Implemented L.H L.m L.D (L.B₀ - 1) online (1 / (L.N online : ℝ)) :=
  ⟨L.Seed online, inferInstance, L.deletionPolicy hn hh online, L.deletion_private hn hh online⟩

theorem implemented_endpoint (hn : 0 < L.n) (hh : L.m ≤ L.h) (online : Bool) :
    IsLeast {d : ℝ | Implemented L.H L.m L.D (L.B₀ - 1) online d}
      (1 / (L.N online : ℝ)) := by
  refine ⟨L.implemented_upper hn hh online, ?_⟩
  intro d hd
  exact L.below_perfect hn hh (L.reduced_lt hh)
    (Implemented.achievable hd |>.relax (le_refl 1))

theorem tv_endpoint (hn : 0 < L.n) (hh : L.m ≤ L.h) (online : Bool) :
    IsLeast {d : ℝ | Achievable L.H L.m L.D (L.B₀ - 1) online d}
      (1 / (L.N online : ℝ)) := by
  refine ⟨(L.implemented_upper hn hh online).achievable, ?_⟩
  intro d hd
  exact L.below_perfect hn hh (L.reduced_lt hh) (Achievable.relax hd (le_refl 1))

theorem event_endpoint (hn : 0 < L.n) (hh : L.m ≤ L.h) (online : Bool) (hc : 1 ≤ c) :
    IsLeast {d : ℝ | AchievableEvent L.H L.m L.D (L.B₀ - 1) online c d}
      (1 / (L.N online : ℝ)) :=
  ⟨(L.implemented_upper hn hh online).achievable.relax hc,
    fun _ hd ↦ L.below_perfect hn hh (L.reduced_lt hh) hd⟩

end Layout
end
end HandoffThreshold

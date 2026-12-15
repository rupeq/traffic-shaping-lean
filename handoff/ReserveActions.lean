import TrafficShaping.MainTheorem
import TrafficShaping.InputReduction
import ToN2Dispatch

/-!
# Starts and payloads for Theorem 1

Use A. Dereviago's finite mechanisms and concrete repairs in TrafficShaping.
Use the checked FIFO matching and dispatch lemmas from ToN2FIFO and ToN2Dispatch.
A private draw is made once, before the input. Its law may have arbitrary real weights.
-/

namespace ToNReserve
open TrafficShaping
open Handoff.Slots (Assignment Matching Serves action fifo fifo_serves fifo_pending)
open Finset
noncomputable section

variable {H m B D : ℕ} {S : Type} [Fintype S] {online : Bool}

/-- Restrict or extend an assignment off the arrival set. -/
theorem feasible_iff_serves (x y : Trace H) : Feasible D x y ↔ Serves D x y := by
  constructor
  · rintro ⟨f, hi, hf⟩
    let g : Assignment H := fun a ↦ if h : a ∈ x then f ⟨a, h⟩ else a
    have hg (a) (ha : a ∈ x) : g a = f ⟨a, ha⟩ := dif_pos ha
    refine ⟨g, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro a ha
      rw [hg a ha]
      exact (hf ⟨a, ha⟩).1
    · intro a ha
      rw [hg a ha]
      exact (hf ⟨a, ha⟩).2.1
    · intro a ha
      rw [hg a ha]
      exact (hf ⟨a, ha⟩).2.2
    · intro a ha b hb he
      rw [hg a ha, hg b hb] at he
      exact congrArg Subtype.val (hi he)
  · rintro ⟨f, hf⟩
    exact ⟨fun a ↦ f a.val,
      fun a b he ↦ Subtype.ext (hf.distinct _ a.property _ b.property he),
      fun a ↦ ⟨hf.tick _ a.property, hf.after _ a.property, hf.deadline _ a.property⟩⟩

private theorem prefix_mem {r : ℕ} {x u : Trace H} (h : tracePrefix r x = tracePrefix r u)
    {a : Fin H} (ha : a.val < r) (hx : a ∈ x) : a ∈ u := by
  have he := mem_prefix.mpr ⟨hx, ha⟩
  rw [h] at he
  exact (mem_prefix.mp he).1

/-- Two feasible runs with the same past inputs and ticks dispatch the same report
at each past real start. The future ticks of the two runs may differ. -/
theorem fifo_transfer {r : ℕ} {x y u v : Trace H} (hx : Serves D x y) (hu : Serves D u v)
    (hin : tracePrefix r x = tracePrefix r u) (hout : tracePrefix r y = tracePrefix r v)
    (a t : Fin H) (ha : a ∈ x) (ht : t.val < r) (he : fifo x y a = t) :
    a ∈ u ∧ fifo u v a = t := by
  induction t using WellFoundedLT.induction generalizing x y u v a with
  | ind t ih =>
    have hm := fifo_serves hx
    have hat : a ≤ t := (hm.after a ha).trans he.le
    have hau : a ∈ u := prefix_mem hin (Nat.lt_of_le_of_lt hat ht) ha
    have hty : t ∈ y := he ▸ hm.tick a ha
    have htv : t ∈ v := prefix_mem hout ht hty
    have hpend : t ≤ fifo u v a := by
      by_contra! h
      have e := (ih _ h hu hx hin.symm hout.symm a hau (Nat.lt_trans h ht) rfl).2
      exact h.ne (e.symm.trans he)
    obtain ⟨b, hb, hba, eb⟩ := fifo_pending htv a hau hat hpend
    have hbt : b ≤ t := hba.trans hat
    have hbx : b ∈ x := prefix_mem hin.symm (Nat.lt_of_le_of_lt hbt ht) hb
    have hp : t ≤ fifo x y b := by
      by_contra! h
      have e := (ih _ h hx hu hin hout b hbx (Nat.lt_trans h ht) rfl).2
      exact h.ne (e.symm.trans eb)
    obtain ⟨c, hc, hcb, ec⟩ := fifo_pending hty b hbx hbt hp
    have hac := hm.distinct a ha c hc (he.trans ec.symm)
    have hab := le_antisymm (hac.le.trans hcb) hba
    exact ⟨hau, hab.symm ▸ eb⟩

theorem same_fifo_action {x y u v : Trace H} (hx : Serves D x y) (hu : Serves D u v)
    (t : Fin H) (hin : tracePrefix (t.val + 1) x = tracePrefix (t.val + 1) u)
    (hout : tracePrefix (t.val + 1) y = tracePrefix (t.val + 1) v) :
    action x y (fifo x y) t = action u v (fifo u v) t := by
  have ht := Nat.lt_succ_self t.val
  refine Prod.ext ?_ ?_
  · have hiff : t ∈ y ↔ t ∈ v := ⟨prefix_mem hout ht, prefix_mem hout.symm ht⟩
    simp [action, hiff]
  · ext a
    simp only [action, mem_filter]
    exact ⟨fun h ↦ fifo_transfer hx hu hin hout a t h.1 ht h.2,
      fun h ↦ fifo_transfer hu hx hin.symm hout.symm a t h.1 ht h.2⟩

/-- Finite private seed with one input-independent law. For online senders the slot
function reads only the seed, slot and arrivals through that slot. Its output includes
the start bit and the payload (empty for padding or no start, singleton for real data). -/
def Implements (online : Bool) (M : Mechanism H m B D) (q : Law S) : Prop :=
  ∃ (out : Input H m → S → Trace H) (send : Input H m → S → Assignment H),
    (∀ x, M.law x = q.map (out x)) ∧
    (∀ x s, (out x s).card ≤ B ∧ Matching D x.val (out x s) (send x s)) ∧
    (online = true → ∃ decideSlot : S → Fin H → Trace H → Bool × Trace H,
      ∀ (x : Input H m) s t, action x.val (out x s) (send x s) t =
        decideSlot s t (tracePrefix (t.val + 1) x.val))

def Implementable (online : Bool) (M : Mechanism H m B D) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (q : Law S), Implements online M q

/-- The broader output-law class used for the converse. -/
def Admissible (online : Bool) (M : Mechanism H m B D) : Prop :=
  online = true → Causal M

theorem implementable_admissible {M : Mechanism H m B D}
    (h : Implementable online M) : Admissible online M := by
  obtain ⟨S, inst, q, out, send, he, _, hstep⟩ := h
  intro hon r _ x u hin
  obtain ⟨decideSlot, hd⟩ := hstep hon
  rw [he x, he u, Law.map_comp, Law.map_comp]
  apply congrArg (fun f : S → Trace H ↦ q.map f)
  funext s
  change tracePrefix r (out x s) = tracePrefix r (out u s)
  ext t
  by_cases ht : t.val < r
  · have heq : tracePrefix (t.val + 1) x.val = tracePrefix (t.val + 1) u.val := by
      ext a
      rw [mem_prefix, mem_prefix]
      exact ⟨fun ha ↦ ⟨prefix_mem hin (ha.2.trans_le ht) ha.1, ha.2⟩,
        fun ha ↦ ⟨prefix_mem hin.symm (ha.2.trans_le ht) ha.1, ha.2⟩⟩
    have hact := hd x s t
    rw [heq, ← hd u s t] at hact
    simpa [action, ht] using congrArg Prod.fst hact
  · simp [ht]

/-- Every seedwise prefix-preserving feasible trace rule can be run with FIFO payloads.
Evaluate the rule on the observed input truncated just after the current slot. -/
theorem implement_repair (q : Law S) (out : Input H m → S → Trace H)
    (hf : ∀ (x : Input H m) s, Feasible D x.val (out x s)) (hc : ∀ x s, (out x s).card ≤ B)
    (hp : online = true → ∀ r, r ≤ H → ∀ x u : Input H m,
      tracePrefix r x.val = tracePrefix r u.val →
      ∀ s, tracePrefix r (out x s) = tracePrefix r (out u s)) :
    Implements online (repairMechanism q out hf hc) q := by
  have hs (x : Input H m) (s : S) : Serves D x.val (out x s) :=
    (feasible_iff_serves _ _).mp (hf x s)
  refine ⟨out, fun x s ↦ fifo x.val (out x s), fun _ ↦ rfl,
    fun x s ↦ ⟨hc x s, fifo_serves (hs x s)⟩, ?_⟩
  intro hon
  let inputOf : Trace H → Input H m :=
    fun z ↦ if h : z.card ≤ m then ⟨z, h⟩ else emptyInput H m
  refine ⟨fun s t z ↦ action (inputOf z).val (out (inputOf z) s)
    (fifo (inputOf z).val (out (inputOf z) s)) t, ?_⟩
  intro x s t
  let z := tracePrefix (t.val + 1) x.val
  have hz : z.card ≤ m := (card_filter_le _ _).trans x.property
  have hin : z = tracePrefix (t.val + 1) (inputOf z).val := by
    have e : (inputOf z).val = z := by simp [inputOf, hz]
    rw [e]
    ext a
    simp [z]
  exact same_fifo_action (hs x s) (hs (inputOf z) s) t hin
    (hp hon _ t.isLt x (inputOf z) hin s)

theorem offline_implementation (hmb : m ≤ B) (q : Law (OffSchedule H B)) :
    Implements false (offMechanism (D := D) hmb q) q :=
  implement_repair q (offRepair (D := D)) offRepair_feasible (offRepair_cap hmb)
    (by simp)

theorem causal_implementation (hm : m ≤ H) (hH : 0 < H) (hmb : m ≤ B)
    (q : Law (OnSchedule H m B)) :
    Implements true (onMechanism (D := D) hm hH hmb q) q :=
  implement_repair q (onRepair (D := D)) (onRepair_feasible hm hH) (onRepair_cap hm hmb)
    (fun _ _ hr x u he s ↦ onRepair_prefix hr x u he s)

#print axioms feasible_iff_serves
#print axioms fifo_transfer
#print axioms same_fifo_action
#print axioms implementable_admissible
#print axioms implement_repair
#print axioms offline_implementation
#print axioms causal_implementation

end
end ToNReserve

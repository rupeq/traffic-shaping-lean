import TimerCalendar
import FiniteRows32

/-! Exact 32-slot comparisons. The kernel checks the expensive runs by first
arrival in FiniteRows32. Here we reassemble those rows in pairList order. -/

namespace TrafficShaping
open PairChecks

theorem full_example_label5 : fullMask 9 10 5 = 0xF0000710 := by decide
theorem full_example_label8 : fullMask 9 10 8 = 0xC2222110 := by decide
theorem early_immediate : fullMask 0 1 9 = 0xFC000003 := by decide +kernel

theorem timer32_ticks :
    timer32 = (List.range 8).map (Handoff.Gap.tick (Handoff.Gap.timer 3)) := by decide

theorem timer32_word : wordAt 4 = timerMask ∧ slotsFrom 32 0 timerMask = timer32 := by
  decide +kernel

theorem full_waits :
    pairList.map (fun p ↦ fullPairWait p.1 p.2) = waitRows.flatten := by
  change (((List.range 32).map pairsFrom).flatten.map _) = _
  rw [List.map_flatten, List.map_map]
  exact congrArg List.flatten rows_checked

theorem wait_fold (f : Nat → Nat → Nat) :
    allPairWait f = (pairList.map (fun p ↦ f p.1 p.2)).foldl (· + ·) 0 := by
  rw [List.foldl_map]
  rfl

theorem full_total : fullTotal = 15882 := by
  rw [fullTotal, wait_fold, full_waits]
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem padded_total : paddedTotal = 16848 := by decide +kernel

#print axioms timer32_ticks
#print axioms timer32_word
#print axioms full_example_label5
#print axioms full_example_label8
#print axioms early_immediate
#print axioms full_total
#print axioms padded_total
end TrafficShaping

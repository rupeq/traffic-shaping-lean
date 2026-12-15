import ReserveTheorem
import Attain
import Deletion
import Finite
import FiniteBatches32

/-! Joint import and axiom checks for both games, the thresholds and the timer. -/

#check ToNReserve.theorem1
#check ToNReserve.theorem1_offline
#check ToNReserve.theorem1_causal
#print axioms ToNReserve.theorem1
#print axioms ToNReserve.theorem1_offline
#print axioms ToNReserve.theorem1_causal
#print axioms ToNReserve.offline_completion
#print axioms ToNReserve.causal_completion
#print axioms ToNReserve.offline_repair
#print axioms ToNReserve.causal_repair
#print axioms ToNReserve.implementable_admissible

#print axioms Handoff.tv_half_sum
#print axioms Handoff.Slots.fifo_serves
#print axioms Handoff.Slots.fifo_pending
#print axioms Handoff.Slots.Matching.payload
#print axioms Handoff.Slots.fifo_dispatch

#print axioms TrafficShaping.Law.privatePair_zero_iff_tv
#print axioms TrafficShaping.Law.privatePair_of_tv
#print axioms TrafficShaping.Law.forbidden_event
#print axioms TrafficShaping.full_row_reduction
#print axioms TrafficShaping.activeRowMinimum_eq_worst
#print axioms TrafficShaping.coverageMatrix_eq_mass
#print axioms TrafficShaping.value_attained
#print axioms TrafficShaping.worst_le_value
#print axioms TrafficShaping.noncausal_converse_bound
#print axioms TrafficShaping.causal_converse_bound
#print axioms TrafficShaping.noncausal_attainment
#print axioms TrafficShaping.causal_attainment
#print axioms TrafficShaping.noncausal_optimum_isLeast
#print axioms TrafficShaping.causal_optimum_isLeast
#print axioms TrafficShaping.repairMechanism_tv
#print axioms TrafficShaping.onMechanism_tv
#print axioms TrafficShaping.onMechanism_causal
#print axioms TrafficShaping.onRepair_prefix
#print axioms TrafficShaping.executeState_eq_of_prefix_eq
#print axioms TrafficShaping.executeState_servedFeasible
#print axioms TrafficShaping.executeState_served_eq
#print axioms TrafficShaping.execute_cap
#print axioms TrafficShaping.execute_eq_of_feasible
#print axioms TrafficShaping.greedy_true_iff_feasible

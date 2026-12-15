# Transmission Budgets and Waiting Times for Hiding Sensor Activity Before a Handoff

Artem Dereviago

## Check the proofs

Use Lean 4.33.1 with the Mathlib revision pinned in [the Lake manifest](../formal/lake-manifest.json). From the repository root, with Git, Bash and elan installed, run

```sh
cd formal
lake exe cache get
lake env bash ../handoff/check.sh
```

The cache supplies dependencies. The script copies only the Lean sources listed in [modules.txt](modules.txt) into an empty temporary directory and rebuilds them sequentially. The first 17 modules come from [TrafficShaping](../formal/TrafficShaping). The other 48 files include the [joint import](AllResults.lean), which checks that the proof families coexist in one Lean environment. The expected last line is `Joint build passed.` Allow several minutes for the finite enumerations. No trace data or network hardware is needed to run the proofs.

## Proof map

| Claim | Lean declaration | Scope |
| --- | --- | --- |
| Theorem 1 | [ToNReserve.theorem1](ReserveTheorem.lean) | For 1 ≤ m ≤ B ≤ H, terminal reserve and offline games, attained least TV and two-sided event loss for each finite ε ≥ 0 |
| Section III-A | [HandoffThreshold.sectionIIIA_endpoints](Threshold.lean) | For H = n(D + m) + h, n ≥ 1 and 1 ≤ m ≤ h < D + m, reducing B₀ by one gives minimum losses 1/(n+1) offline and 1/n online |
| Theorem 2 | [Handoff.Slots.Window.theorem2](Attain.lean) | Common component at equality, lower bounds and joint causal attainment for the workload |
| Uniform pairs | [Handoff.Slots.Window.uniformPairs_minima](ToNPairCorollary.lean) | For H = 10n + 2, n ≥ 3, m = 2, D = 8, B ≥ 2n + 2 and 0 ≤ δ < 1, the timer attains minimum wait among idle-cost minimizers |
| Ten-label totals | [TrafficShaping.full_total and padded_total](Finite.lean) | 15,882 and 16,848 slots over 496 pairs and ten labels. Divide by 9,920 for slots per report |
| Finite tests | [TrafficShaping.Audit32.batches_checked](FiniteBatches32.lean) | Kernel evaluation of the [mask, service, prefix and TV tests](FiniteAudit32.lean) on the enumerated inputs |

The theorem statements give the precise hypotheses. The threshold game has its own finite encoding in `HandoffThreshold`. The joint import checks compatibility. It does not assert an isomorphism between every representation. The optimality claim fixes minimum idle cost. The eight-start Full cap comparison does not establish a global optimum.

The [reproduction archive](https://github.com/rupeq/handoff-scheduling-artifact/releases/tag/v1.1.0) provides separate numerical checks and the Ethernet measurements. The proofs concern the mathematical model and exact finite computations. They do not certify sensor timestamps, device behavior, statistical inference or the entire article.

# A common late sampling schedule for all closed initial conditions

[closed_detector](lean/NetSlowCoreBoundaryDetector.lean) proves the
fixed-parameter zero-growth case of [169](169_crossings.md). Fix positive
rates and totals with R above the closed set point, and the positive
equilibrium on those totals. There is one finite list of nonnegative
time offsets and one positive margin for all nonnegative solutions on
that class starting outside the absorbing corner. If a solution fails
to converge to the equilibrium, then at every sufficiently late base
time the list detects both positive and negative excursions beyond the
margin for free OmpR-P, the removal complex and its formation flux.
The last two readings occur together for each sign. The onset time may
depend on the initial condition. In particular one-sided asymptotic
approach of free OmpR-P to its set point suffices for convergence.

For any nonnegative growth rate the [stock barrier](lean/NetSlowCoreBoundaryBarrier.lean)
on a compact invariant set with positive stock in the closed case is

    W ≥ min(R − Y, E + R).

At a minimum below this value, free output exceeds Y and replacement
has positive driving force. At least one term of the drift is strictly
positive, contradicting stationarity at the minimum. For each admissible
closed orbit the persistence estimate first gives positive stock on its
omega set. The barrier then removes dependence on the starting stock.
[Local attraction](lean/NetSlowCoreBoundaryClosed.lean) excludes a
fixed ball about equilibrium from all nonconverging closed trajectories.
These two estimates give a [common compact set](lean/NetSlowCoreBoundaryGap.lean)
for their limit points.

The [transfer](lean/NetSlowCoreBoundaryLate.lean) from complete paths
to late samples holds also for varying parameters whenever all limit
points belong to a common compact family as in [441](441_compact_samples.md).
If misses recur arbitrarily late, a subsequence of [translated paths](lean/NetSlowCoreBoundaryTail.lean)
limits to a complete solution missing every offset. This contradicts
the finite sampling theorem. See [late_joint and late_output](lean/NetSlowCoreBoundaryFamily.lean).

Uniformity over arbitrary compact parameter ranges still requires
separation near the moving positive equilibrium and exclusion of
failures approaching the zero-growth threshold or subcritical regime.
The offset list and margin are existential.

# Uniform late crossings through zero growth

[detector](lean/NetSlowCoreBoundaryDecision.lean) proves [169](169_crossings.md)
with a finite sampling schedule and a converse. Fix any compact set
of kinetic rates, growth and totals with all rates and totals positive
and growth nonnegative. There exist one finite list of nonnegative
time offsets and one positive margin for the whole set. Consider the
positive steady state at the prescribed totals and any solution from
an admissible start. For zero growth require regulator total above
the set point, the prescribed totals and exclusion of the absorbing
corner. For positive growth every nonnegative start qualifies.

At every sufficiently late base time, failure to converge to that
steady state is equivalent to the following readings at the scheduled
offsets. The removal complex and its formation flux are both above
their equilibrium values by more than the margin at one offset and
both below by more than the margin at another. At zero growth free
OmpR-P also shows both excursions, possibly at different offsets.

The proof collects [obstructions](lean/NetSlowCoreBoundaryWitness.lean)
on invariant sets missing equilibrium. The [stock bound](lean/NetSlowCoreBoundaryPass.lean)
survives limits of such sets because [445](445_uniform_band.md) excludes
limits at and below the closed threshold. In the [closure](lean/NetSlowCoreBoundaryClosure.lean)
of the records, both the equilibrium and the observed state therefore
remain away from the absorbing corner, and [443](443_uniform_gap.md)
keeps them distinct. Every [nonconverging orbit](lean/NetSlowCoreBoundaryOrbit.lean)
contributes all its limit points to this compact family. Apply
[442](442_closed_detector.md) for [each sign](lean/NetSlowCoreBoundarySchedule.lean)
and take the union of schedules and the smaller margin. On converging
trajectories continuity makes the readings eventually smaller than
the margin.

The onset of reliable detection can depend on the trajectory.
The proof supplies no numerical offsets, sensitivity, or transient
cutoff. It neither establishes nonconvergence nor certifies convergence
from a single finite observation at an unspecified time.

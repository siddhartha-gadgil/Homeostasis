# Uniform finite sampling on compact families of complete trajectories

[uniform_joint and uniform_output](lean/NetSlowCoreBoundaryUniform.lean)
give an intermediate uniformity result for [169](169_crossings.md).
Let K be compact in the space of rates, growth, totals, positive steady
state and current state. Assume positive rates and sensor total,
nonnegative growth, nonnegative states with the prescribed totals,
and exclude equality with the steady state. At zero growth require
positive critical stock. Consider all complete trajectories in K
with constant parameters and steady state.

For each sign there are a finite list of nonnegative sampling offsets
and a positive margin common to every such trajectory. At one of
these offsets the removal complex and its formation flux simultaneously
deviate from their steady values in that direction by more than the
margin. On zero-growth families there is a separate list and margin
for free OmpR-P. Any time can serve as origin since translated complete
trajectories remain in the family.

The [path space](lean/NetSlowCoreBoundaryPaths.lean) is compact by
a uniform velocity bound and Arzelà–Ascoli. Local uniform convergence
of the velocity and state preserves the ODE. Each path has a compact
[omega limit set](lean/NetSlowCoreBoundaryHit.lean) at its own fixed
parameters in K. Apply [439](439_closed_joint.md) or
[440](440_closed_output.md) there to obtain a strict excursion, hence
a positive reading at a finite time on the path. A
[finite subcover](lean/NetSlowCoreBoundarySamples.lean) supplies
the offsets and margin.

To obtain the full conclusion for late windows on arbitrary
nonconverging forward trajectories we still need a common compact
region of this kind for their limit sets, as in [35](35_gap.md),
and the passage back from complete paths to late samples.

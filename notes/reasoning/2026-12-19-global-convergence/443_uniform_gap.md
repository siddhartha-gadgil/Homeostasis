# Uniform exclusion of a moving positive equilibrium

[uniform_gap](lean/NetSlowCoreBoundaryNear.lean) proves the local
separation needed in [35](35_gap.md) for compact invariant sets.
Fix positive kinetic rates, nonnegative growth and a positive steady
state p. There is a common δ > 0 for all nearby parameter and
equilibrium pairs. Every compact invariant set on the corresponding
totals that excludes its equilibrium stays at distance at least δ from
that equilibrium. Growth may approach zero.

The two total directions lose strict linear decay at zero growth.
[Project](lean/NetSlowCoreBoundaryTangent.lean) to the six coordinates
of the Hurwitz theorem and pull the Lyapunov form back to eight
dimensions. It is coercive on the kernel of the totals. Strict
negativity of its derivative on the unit sphere in this kernel
[persists](lean/NetSlowCoreBoundaryMetric.lean) for nearby matrices.
The exact difference of velocities equals the Jacobian at the
midpoint applied to the difference of states. This gives a common
radius r of strict quadratic decrease along the prescribed class.

[Minimize](lean/NetSlowCoreBoundaryMinimum.lean) the quadratic form
of displacement from the moving equilibrium on the invariant set.
A complete trajectory through the minimizer has derivative zero
there. Thus the minimizer is at distance at least r, giving a uniform
positive lower bound on the quadratic form everywhere on the set.
Continuity at zero gives the asserted distance gap. This avoids
having to construct a parameter-dependent attraction time.

The estimate concerns invariant sets. It does not give the same
distance bound on the transient portion of an arbitrary forward
trajectory. Limits at which the equilibrium ceases to be positive
require separate analysis.

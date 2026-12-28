# 368. Global stability for slow catalytic transfer at arbitrary complex residence time

[Lean theorem `SlowCore.slow_global`](lean/NetSlowCoreConvergence.lean).
Use the notation of [361](361_slow_certificate.md). Fix the positive
rates A,B,C,D,F,N,O and constants 0 < l ≤ H. There is a common δ > 0
such that

    l ≤ kE ≤ H,    0 < J < δ

implies global asymptotic stability of the positive equilibrium.
All kinetics and totals are positive. Allow every growth rate m > 0
and all nonnegative starts, even off the target totals. At m = 0
require R > Y and the prescribed totals, excluding only the absorbing
state with all sensor and all regulator phosphorylated. Attraction is
uniform on compact sets of admissible starts for fixed parameters.
The proof supplies no numerical δ or uniform rate of convergence.

## Biological scope

J measures phosphate delivery from an already bound transfer complex.
A low catalytic rate can prolong sequestration when dissociation U is
also slow. The cutoff here is independent of U, of transfer association
b and of the regulator pool R. In particular it works when both exits
become slow and association becomes fast. The earlier explicit estimate
in 361 required a positive lower bound on U+J. The new theorem controls
all eight concentrations, allowing damped or very long transients.
It does not establish that a particular measured strain satisfies the
cutoff. The requirement on kE, the removal association rate times sensor
dosage, remains. This closes part of the gap to the informal result in
[123](123_uniform_slow.md).

## From a projected core to an equilibrium

Assume failure. For sufficiently small J the [planar estimate](364_planar_failure.md)
and [corrected coordinates](365_corrected_output.md) apply on every
admissible compact invariant core. The two projected velocities have
directional upper slopes J/4 and −J/2. Swapping states at equal values
of one coordinate in the same inequalities bounds absolute changes of
its velocity by a constant times changes of the other coordinate.
These constants may depend on all parameters because we work on a
single putative counterexample after selecting the small-J cutoff.

[Projected stationarity](lean/NetSlowCoreStationary.lean) implies full
stationarity. Lift a complete path through the point and divide the
coordinate bounds by the absolute time increment. Passing to the limit
bounds every absolute species velocity by a finite multiple of the sum
of the two absolute projected velocities. Equilibrium uniqueness thus
gives at most one projected stationary point on the core.

By [366](366_no_cycles.md) a nonconstant complete path in this core
would be injective. Its projection remains injective and satisfies the
[excursion estimate](367_excursions.md). At either end of time compactness
gives a cluster point and arbitrarily separated pairs of visits to its
neighborhoods. If any signed coordinate velocity is positive there,
the compact image of states where it is at most half that value stays
a positive distance away. The [regular return obstruction](lean/NetSlowCorePass.lean)
therefore applies. Applying it to both signs of each coordinate forces
[zero velocity](lean/NetSlowCoreRest.lean) at every cluster point.

The two ends must now share a stationary point. Choose a time when the
path is elsewhere. On a short fixed interval around that time the
squared speed and distance from the common point are bounded below by
positive constants. Visits arbitrarily close to the common point before
and after this interval give excursions of arbitrarily small cost
containing the interval, a [contradiction](lean/NetSlowCoreEnds.lean).
This uses only subsequential approach in either direction.

The [abstract exclusion](lean/NetSlowCoreLimit.lean) and its
[chemical application](lean/NetSlowCoreRigidity.lean) force every
complete trajectory on the core to be constant. Uniqueness makes the
core a singleton. The existing compact-core theorem then gives the full
stability conclusion.

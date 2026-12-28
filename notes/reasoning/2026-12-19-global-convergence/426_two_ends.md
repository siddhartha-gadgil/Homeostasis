# A topological criterion for excluding bounded binding limits

In the setting of [425](425_first_sign.md), suppose one also finds
continuous functions V and D on the trajectory closure with

    V' + D ≤ (a+ηa')y',   D ≥ 0,   D=0 ⇒ j'=0.

Here j is phosphate delivery flux. It equals Ft at instantaneous
transfer. [This excludes the normalized path](lean/NetSlowCoreAbundantFiniteTest.lean).
The sign hypothesis is still to be verified under the kinetic tests.

## Limits in both directions

The function W−V is nondecreasing with derivative at least D.
[Time translates](lean/NetSlowCoreAbundantFiniteEnds.lean) at either
end admit complete limiting trajectories in the compact closure.
On each such trajectory W−V is constant, equal to its corresponding
extreme value. If D were positive anywhere along it, continuity
and joint convergence would give a common positive lower bound on
a short interval of nearby translates. The mean value theorem would
then give a fixed increase of W−V, which is
[impossible](lean/NetSlowCoreAbundantFiniteFlat.lean).

Hence j is constant on both limits. The stage equations give
[constant upstream readings](lean/NetSlowCoreAbundantFiniteRigid.lean)
i,t,z,a successively. The sensor total fixes h, and the binding
coefficient of y is strictly positive by [423](423_finite_entropy.md).
The donor pool and j determine c for positive transfer time τ.
At τ=0 the last pooled equation determines c directly. The regulator
total then fixes the [remaining species](lean/NetSlowCoreAbundantFiniteFixed.lean).

The stationary equations thus force both limiting trajectories
to be zero. Both extremes of W−V coincide, so D vanishes on the
original path too. It must therefore vanish as a state deviation,
contradicting normalization. This [two-sided argument](lean/NetSlowCoreAbundantFiniteLimits.lean)
excludes a complete excursion even when all its long-time averages
agree with those at equilibrium. It requires neither local stability
nor a positive definite storage function.

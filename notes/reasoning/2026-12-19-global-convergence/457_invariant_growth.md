# 457. An invariant probability with nonnegative transverse growth

[Lean theorem Rim.invariant_growth](lean/NetSlowCoreBoundaryTransverse.lean)
combines [455](455_escape.md) and [456](456_occupation.md).
Assume positive rates and totals and a failure of convergence to the
positive equilibrium as in [455](455_escape.md), including the supercritical
case at zero growth. Then there is a compact minimal invariant set S
in the basin boundary, free of rest points, and an invariant probability
on pairs (x,v) with x in S, v of unit sup norm, both total variations
zero, and v Euclidean orthogonal to the field F(x). It satisfies
$$
  \int \frac{v^\top DF(x)v}{v^\top v}\,d\mu(x,v)\ge 0.
$$

Here a time shift evolves x by the physical equations and v by their
linearization, then projects v orthogonally off the new field direction
and normalizes it. The probability is preserved at every real time.
The smooth extension used to define these maps agrees with the physical
equations and their derivatives along S. See [carry](lean/NetSlowCoreBoundaryCarry.lean)
and [transport](lean/NetSlowCoreBoundaryTransport.lean).

For the perturbation w from [455](455_escape.md), write V = w - b F
for its orthogonal projection. Since F itself solves the variational
equation along the orbit, V' = DF V - b' F. Orthogonality cancels the
second term when differentiating log Euclidean length. The resulting
[rate](lean/NetSlowCoreBoundaryProjectRate.lean) is unchanged by rescaling
V. Its primitive is nonnegative at all future times because even the
sup norm of V is at least one. Apply [456](456_occupation.md) on the
compact section to obtain the same probability for growth and every
time shift.

This proves the invariant growth implication of [36](36_transverse.md)
using sup normalization of directions and Euclidean logarithmic growth.
The explicit Euclidean unit-vector differential equation in that note
is not needed here. Under the model hypotheses, strict negativity for
every candidate invariant probability would rule out failure. A zero
mean is still possible under this necessary condition. The theorem does
not assert positive growth, oscillation, or a counterexample.

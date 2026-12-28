# 461. An obstruction at matched reaction speeds

Take the [globally stable example](460_area_test.md) at zero dilution.
Let p be its positive equilibrium, F its velocity, J the Jacobian and
D = FᵀF. Fix any C¹ function P of all eight concentrations and any
real function c of squared speed. For every neighbourhood of p and
every sufficiently small s > 0, there is a strictly positive state x
in that neighbourhood on the prescribed totals, with D(x) = s², and
a Euclidean unit vector v preserving both totals and perpendicular to F,
such that

    vᵀJv + c(D) FᵀJF/D + dP(x)[F] > 5.

[Lean statement](lean/NetSlowCoreBoundaryScalarLimit.lean), in the
time units of the example, after multiplication by D. No continuity
or boundedness of c is assumed. Even the speed threshold can be chosen
independently of c. Thus a smooth correction based on concentrations
cannot repair the pointwise Euclidean test, even with an arbitrary
speed-dependent longitudinal coefficient.

The [stronger statement](lean/NetSlowCoreBoundaryRayFailure.lean)
allows P(x,v) with P(p,v) independent of v. Replace dP(x)[F] by
dP(x,v)[G]/D with the cleared field G of [458](458_moment_law.md).

## Two approaches to the equilibrium

Use the following [exact rays](lean/NetSlowCoreBoundaryRays.lean).
Rows give a displacement d, the corresponding velocity f, and a
transverse direction w before normalization.

| | d | f | w |
|---|---|---|---|
| Low | (−1,1,0,0,0,0,0,0) | (3,−3,1,0,0,0,1,−1) | (−1,−1,0,1,−1,1,0,0) |
| High | (0,−1,−1,0,−2,0,0,2) | (3,1,1,−49/50,101/50,−1/50,2,−4) | (0,−1,1,0,0,0,0,0) |

The two binding products are affine on each ray, so F(p+td) = tf
exactly. Set t = s/|f| and v = w/|w|. Each direction preserves the
totals, and w is perpendicular to f. At p the [exact sign checks](lean/NetSlowCoreBoundaryRaySigns.lean)
give, for L = fᵀJf/|f|² and A = vᵀJv,

* Low has L < 0 and A + L > 75.
* High has L > 0 and A + L > 5.

Along either ray, G/s² extends continuously to zero with concentration
component zero. The derivative of P at p annihilates the remaining
directional component by the flatness hypothesis. Thus for both rays,
A + L + dP[G]/s² > 5 at all sufficiently small positive speeds, with
the signs of L unchanged. Choose Low if c(s²) ≤ 1 and High otherwise.
The additional term (c(s²)−1)L is nonnegative.

The example has about 36 OmpR per EnvZ and 17/84 of OmpR phosphorylated
at equilibrium. Local transient growth is compatible with global
stability in that regime. This calculation concerns instantaneous tests
over all positive states. It leaves open anisotropic metrics, corrections
with genuine direction dependence at p, and tests restricted to the
candidate invariant sets separated from stationary points in [460](460_area_test.md).

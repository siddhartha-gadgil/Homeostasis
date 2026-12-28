# 459. Weighted variance and a non-strict convergence criterion

On any compact set of physical parameters there is a single δ>0 with
the following property. Suppose convergence fails in the regime of
[455](455_escape.md). On any corresponding minimal basin boundary set
S, **every** probability ν satisfying the smooth moment law in
[458](458_moment_law.md) satisfies, for every species i and real a,

    ∫ D (xᵢ − a)² dν ≥ δ ∫ D dν,     D = FᵀF.

This is [Rim.uniform_gap](lean/NetSlowCoreBoundaryMomentGap.lean).
In particular it holds for the same ν as the nonnegative growth
constraint. The denominator is strictly positive because S contains
no rest points. Minimizing over a gives the variance bound under the
normalized D-weighted marginal. The constant is existential.

### Proof

For a C¹ concentration observable P, use P composed with the time-t
flow as a test in the smooth moment law. The flow derivative transports
the velocity. The resulting integral is the time derivative of the
D-weighted average of P along the flow. Tau Ceti's compact-support
differentiation theorem applies since the lifted section is compact.
Thus the [average](lean/NetSlowCoreBoundaryBaseMean.lean) is constant.
This step uses C¹ tests, not a converse for polynomial tests alone.

Every point of S returns arbitrarily late to its own neighbourhood.
The common late sampling test of [452](452_eight.md) therefore gives
the [finite sum bound](lean/NetSlowCoreBoundaryEdgeSpread.lean) at
every point of S. Integrate after multiplying by D. All sampled squared
deviations have the same weighted integral by the preceding argument.

### Consequences for convergence

Write B = D σ + dP[G] as in [458](458_moment_law.md). For a single
species i, reference a, and c ≥ 0, it suffices that at all moving
states and allowed directions in the prescribed-total class,

    B + c D (xᵢ − a)² < c δ D.

This [relaxation](lean/NetSlowCoreBoundaryGapCriterion.lean) allows
a positive error close to the reference. When δ is unknown, there is
also a [qualitative test](lean/NetSlowCoreBoundaryZeroLevel.lean).
It suffices to prove B ≤ 0 and that B = 0 implies xᵢ = a. Indeed, a
failure would force B to vanish almost surely by the moment law,
contradicting the weighted variance gap. The test permits an equality
set containing many moving states. The chosen species can be free
OmpR-P or any of the other seven species. These constraints describe
deterministic model fluctuations, independent of measurement noise.

The tests remain conditional. A certificate P valid under the desired
kinetic inequalities is still needed.

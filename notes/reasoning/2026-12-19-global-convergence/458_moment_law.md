# 458. Transverse moment constraints and a convergence test

[Lean theorem Rim.necessary_moments](lean/NetSlowCoreBoundaryMomentFailure.lean)
proves the forward moment assertion of [36](36_transverse.md) under the
failure assumptions in [455](455_escape.md). This includes zero growth
above threshold. Let F be the physical field, J its Jacobian, and set

    D = FᵀF,   σ = vᵀJv,   L = (JF)ᵀv + FᵀJv,
    G = (D F, D(Jv − σv) − L F).

Then there is a compact minimal invariant set S in the basin boundary,
free of rest points, and a probability ν on pairs (x,v) with x in S,
v of Euclidean length one, perpendicular to F, and preserving both
protein totals to first order. It satisfies

    ∫ D σ dν ≥ 0,        ∫ dP[G] dν = 0

for every continuously differentiable real P on pairs.
All expressions in these tests are polynomial when P is polynomial,
since the original field is quadratic. Lean uses the explicit
[cleared field](lean/NetSlowCoreBoundaryPolynomial.lean) and arbitrary
C¹ tests. This proof does not need a polynomial approximation theorem.

## Proof

Use the transverse variation from [455](455_escape.md). Project off
the velocity and divide by the Euclidean length. Differentiating
orthogonality fixes the velocity coefficient and gives exactly
v' = Jv − σv − (L/D)F
([spin_rate](lean/NetSlowCoreBoundaryAngular.lean)).
The derivative of log projected length is σ and the log is bounded
below on the future half-line. Apply the separation argument from
[456](456_occupation.md) with the functional evaluated at g/D and
renormalized by its value on 1/D. This is valid since D is positive
on S. The [weighted functional](lean/NetSlowCoreBoundaryClockMeasure.lean)
gives the same ν for every test. The primitive of dP[G]/D along the
lifted path is bounded by compactness.

## Consequence

[Rim.dual and Rim.convergence](lean/NetSlowCoreBoundaryDual.lean)
give a sufficient test for convergence to the positive equilibrium.
Find one C¹ function P such that

    D σ + dP[G] < 0

everywhere in the nonnegative prescribed-total class with F nonzero,
for all permitted directions v. A failure would yield a point with
nonnegative left side on the same S for each P, by taking the maximum
and using the two integral constraints. Strict negativity handles
even a candidate with exactly zero mean growth. No uniform negative
margin at the equilibrium is required. The criterion applies to all
admissible starts, including off-class starts at positive dilution.

The test is conditional. No function satisfying it over the whole
kinetic range has been constructed. The converse from polynomial
tests to invariant measures and the simultaneous weighted variance
bounds are separate questions.

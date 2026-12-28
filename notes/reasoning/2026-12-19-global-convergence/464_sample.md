# 464. A common area metric for strong transfer binding

**Theorem.** With transfer association b = 100 and every other rate
equal to one, assume

    0 < E ≤ 1/5,    2+E ≤ R ≤ 8,    m ≥ 0.

Then the positive steady state is globally asymptotically stable.
At positive growth all nonnegative starts qualify. At zero growth
take the prescribed totals and exclude the absorbing corner. The
set point is 1 and R is automatically above it.
See [sample_global](lean/NetSlowCoreBoundarySampleGlobal.lean).

The [example in 460](460_area_test.md) lies in this range. Its
stability already followed from [176](176_competition.md), and
[461](461_matched_speed.md) rules out a family of scalar corrections
arbitrarily near its equilibrium. A directional metric works even
uniformly across dosages and growth rates. This proof needs no
equilibrium phosphorylation measurement. It allows R/E as low as
11 and does not require the growth comparison in 176. These rates
are a constructed test of the method. No experimental fit is claimed.

## Reproducible certificate

Use the [twelve-matrix criterion](463_strip.md) with B = 1/5,
L = 2, U = 8, H = 7/5, d = 0. Order the tangent coordinates as
(a,t,p,c,y,h). Protein conservation determines the remaining
coordinates z = −a−t−p−c−h and r = −c−y−h. Use q(v) = vᵀPv with

    P = [ 47    2    7    7  −25   13
           2   58   35   35   25   13
           7   35  100   98   59   32
           7   35   98   98   59   32
         −25   25   59   59   67   16
          13   13   32   32   16   33 ].

Take ℓ = (28,−28,−61,−61,−67,−10) and use the same functional
ℓv/10 and decay parameter 2/5 at all vertices.
The [upper comparison](lean/NetSlowCoreBoundarySampleUpper.lean)
certifies that 80P − ℓᵀℓ dominates 1/100 times the identity, also
proving positivity of P. For each reduced Jacobian J the
[twelve square decompositions](lean/NetSlowCoreBoundarySampleSquares.lean)
certify positive semidefiniteness of

    ℓᵀℓ − 40P − 100(PJ + JᵀP).

The [coordinate reduction](lean/NetSlowCoreBoundarySample.lean) and
[Jacobian identity](lean/NetSlowCoreBoundarySampleCost.lean) link the
certificates to the original eight equations. Numerical optimization
suggested the metric. The Lean proof uses only exact rational identities
and inequalities.

# 467. Global stability at enhanced ATP binding for all transfer association rates and regulator totals

**Theorem.** In the [unequal-rate family](465_wide.md) take effective ATP
binding C, transfer association b and removal association K. The eight
other first-order rates equal one. Assume

    2 ≤ C ≤ 4,    KE ≤ 2.

Then [global asymptotic stability](lean/NetSlowCoreBoundaryHexGlobal.lean)
holds for every positive b,K,E,R and nonnegative dilution m subject
to these inequalities and the usual boundary convention. At positive
growth take any nonnegative start. At zero growth require R > C/K
and the prescribed totals, excluding the absorbing corner.

This removes the entire disjunction on bE and R in 465. Transfer binding
can be arbitrarily fast even close to the regulator threshold. For
positive growth the result also covers low regulator dosage. It needs
no measured phosphorylation level or regulator-to-sensor abundance
ratio. The remaining bound compares the largest possible removal
binding rate per free OmpR-P with the total chemical exit rate from
the removal complex. The specified first-order rates are a mathematical
family, with no claim of a joint experimental fit.

## Three measurements

Use the [finite maximum theorem](466_envelope.md). For each tangent
vector take six coordinates (a,t,d,y,h,p), where d = p+c. Equivalently
d = p−r−y−h by conservation of regulator. The latter formula defines
the projection even off the tangent space. Write X = (a,t,d,y,h).
For a pair of tangent vectors let B be the ten lexicographically ordered
minors of X and let L(v) denote the five minors of v against X, with
v in the first row. Set

    Qᵢ = Bᵀ D B + L(vᵢ)ᵀ F L(vᵢ),    (v₀,v₁,v₂) = (p,r,p−r).

The two [integer forms](lean/NetSlowCoreBoundaryHexForms.lean) have
[positive lower bounds](lean/NetSlowCoreBoundaryHexBounds.lean).
The fifteen coordinates x = (B,L(p)) cannot [all vanish](lean/NetSlowCoreBoundaryHexMinors.lean)
on independent tangent pairs. In particular Q₀ is strictly positive.
These functions obey the [area identities](lean/NetSlowCoreBoundaryHexWeights.lean).

The two transfer maps leave X unchanged. On (p,r) they act as
(0,r−p) and (p−r,0), respectively. Thus after either map all three
measurements are bounded by the old Q₂. Along the segment to each
image the minors are [affine](lean/NetSlowCoreBoundaryHexJump.lean),
giving the [convexity and endpoint inequalities](lean/NetSlowCoreBoundaryHexReset.lean).
This eliminates both transfer binding coefficients regardless of size.

## Verification of strict decrease

With A = Ka and Y = Ky using the actual binding reactants, the
[remaining variation equation](lean/NetSlowCoreBoundaryHexFlow.lean)
at zero dilution in the six coordinates is

    a' = (−2−Y)a − t − d − Ay + h
    t' = −Ca − (C+2)t − Cd − Ch
    d' = t − d + p
    y' = −Ya + d − Ay + h − p
    h' = Ya + Ay − 2h
    p' = t + d − p.

Here the lowercase quantities in the equations denote perturbations.
The induced equation on the minors gives the [derivatives](lean/NetSlowCoreBoundaryHexDerivative.lean)
of the three forms. On every candidate invariant set, A ≤ 2 and
Y ≤ C + (3/2+C/2)KE ≤ 11 by the recurrent output ceiling.

At each of the eight corners of [2,4] × [0,2] × [0,11] for (C,A,Y)
and for all three indices i, certify

    −10 Qᵢ' + Σⱼ Mᵢⱼ (Qⱼ − Qᵢ) ≥ ‖x‖²,
    M = [[0,5,3],[1,0,1],[3,6,0]].

At a maximal Qᵢ the sum is nonpositive. Thus every active derivative
is strictly negative, including at ties. The [interpolation](lean/NetSlowCoreBoundaryHexCorners.lean)
in C and the rectangle argument of 466 handle the full box. Dilution
further decreases each positive measurement.

The [rational checker](computations/verify_transfer_envelope.py) records
the matrices independently. Lean checks all 24 inequalities by explicit
sums of squares in [part one](lean/NetSlowCoreBoundaryHexTest0.lean),
[part two](lean/NetSlowCoreBoundaryHexTest1.lean),
[part three](lean/NetSlowCoreBoundaryHexTest2.lean) and
[part four](lean/NetSlowCoreBoundaryHexTest3.lean).
The proof does not depend on the numerical search or Python execution.

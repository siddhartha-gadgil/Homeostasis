# 465. Global stability at enhanced ATP binding with unrestricted transfer association

**Theorem.** Use model units with the eight first-order rates other than
ATP binding equal to one. Write C for effective ATP binding, b for
transfer association and K for removal association. Take positive
totals E,R, positive b,K and dilution m ≥ 0. Assume

    2 ≤ C ≤ 4,    KE ≤ 2,
    bE ≤ 2    or    R ≥ C/K + (3 + C/2) E.

Then the positive equilibrium is globally asymptotically stable.
For positive dilution allow all nonnegative starts. At zero dilution
require R > C/K, the prescribed totals and exclusion of the absorbing
corner. See [wide_global](lean/NetSlowCoreBoundaryWideGlobal.lean).

The second alternative allows any transfer association strength.
It compares the regulator pool above the undiluted set point with
four to five sensor pools. The first alternative can be used even
at positive growth below the set point. The condition KE ≤ 2 compares
the maximal removal binding rate per free OmpR-P with the total
chemical exit rate from its complex.

In this family the productive ATP capture ratio of
[176](176_competition.md) is C/2, ranging from one to two. Above 6/5
that earlier comparison cannot hold even at zero growth. Here we need
no measurement of equilibrium phosphorylation and impose no upper bound
on growth. Eight first-order rates are fixed and no experimental
calibration of their equalities is implied. This is a different family
from [464](464_sample.md).

## A supply bound on the transfer reaction

On a candidate invariant set obstructing convergence, write a,p,r,y for
ADP-bound sensor, phosphorylated sensor, free unphosphorylated regulator
and free OmpR-P. For general rates set H = Y + (1 + α + β) E as in
[463](463_strip.md). Then y ≤ H and r ≥ R−E−H.
If M bounds both the phosphorylation rate F and transfer dissociation
rate I, at a maximum of p on that set

    b p r = F t + I c − m p ≤ M E.

Here t and c are ATP-bound sensor and the transfer complex. Thus
bp ≤ D everywhere if either bE ≤ D or ME ≤ D(R−E−H).
See [capture_bound](lean/NetSlowCoreBoundaryWidePeak.lean) and the
[general area test](lean/NetSlowCoreBoundaryWideCore.lean).
In our family H = C/K + (3/2 + C/2) E. Taking M = 1 and D = 2
gives the stated alternatives. Consequently the candidate set satisfies

    Ka ∈ [0,2],    bp ∈ [0,2],    Ky ∈ [0,11],    br ≥ 0.

## One metric for an unbounded family of Jacobians

Use tangent coordinates (a,t,p,c,y,h) as in 464, now with the
[metric](lean/NetSlowCoreBoundaryWide.lean)

    [ 1000  248  163  163 −110  615
       248  504  419  419   50  231
       163  419  581  464  127  215
       163  419  464  464  127  215
      −110   50  127  127  142    3
       615  231  215  215    3  656 ].

Columns three and four differ only in the third row. Consequently
br contributes [exactly](lean/NetSlowCoreBoundaryWideCost.lean)
−234 br vₚ² to the derivative of the quadratic form in direction v.
Dropping it gives an upper bound. At br = m = 0 the sixteen vertices
of the box for (C,Ka,bp,Ky) pass the [two quadratic comparisons](462_gram.md)
by [rational sums of squares](lean/NetSlowCoreBoundaryWideSquares.lean).
The scalar and linear functional vary by vertex. The resulting plane
inequality is [affine](lean/NetSlowCoreBoundaryWideAffine.lean) in
these four parameters, so [interpolation and the dilution shift](lean/NetSlowCoreBoundaryWideBox.lean)
give strict contraction throughout the required range. Numerical search
suggested the coefficients. Lean checks the identities and inequalities
directly.

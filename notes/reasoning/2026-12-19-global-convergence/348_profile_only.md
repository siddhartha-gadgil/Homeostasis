# 348. A concentration profile alone can certify global stability

**Theorem.** There exists ε>0 such that for any positive kinetic rates,
growth m>0 and positive totals, a positive steady profile that is a
positive multiple of a vector within ε in sup norm of
(1,2,5,10,597,3,199,1) is globally asymptotically stable. Attraction is
uniform on compact sets of nonnegative initial states for each fixed
parameter choice. See [Cube.cone](lean/NetCubeGlobal.lean).

This removes both kinetic bounds of [347](347_open_coupling.md). At
the center the ratio of regulator to sensor is 800/22, pooled
phosphorylation is 25 percent and the two concentrations a,h agree.
No dissociation or catalytic rates need be measured if the full steady
profile is known to lie in this cone. At a fixed positive profile and
growth rate all five rates A,D,I,N,O may be chosen independently, the
remaining six being determined as in [343](343_profile.md). Here I is
transfer dissociation, U in the paper. Changing one rate in isolation
need not preserve this profile. This result gives no numerical
tolerance, common settling time, or claim that the synthetic center
has been measured in cells. It does not cover all concentration ratios.

## Four bounded parameters

For O≤80m use 343. For O≥80m use deviations v=(X,Y,U,C,H,W) as in
346 and the positive steady profile p=(a,z,t,P,r,c,y,h), writing r',y'
for current free regulator concentrations. Define

    l=A/(A+m),  d=D/(D+F+m),  i=I/(J+I+m),  n=N/(O+N+m),
    S=diag(1−d,1,1−i,1−n,1).

Normalize the velocity by multiplying its first component by O/(A+m)
and the last five by S. By the [steady balances](lean/NetCubeMotion.lean)
the resulting vector Bv has entries

    O[(a+(1−l)h)/z (Y−X)+lH−X],
    (F+m)[(t/z)(X−Y)+d(U−Y)]+(1−d)(JC−mY),
    F(Y−U)+JC−mU,
    (J+m)c/(Pr)[−r'(U+C)−P(W+C)]−(J+m)C,
    (O+m)h/(ay)[y'(X−H)+a(W−H)]−(O+m)H,
    JC−OH−mW,

where Jc=Oh+m(y+h), Ft=Oh+m(y+h+P+c). Thus B is independent of i,n.
The second row alone depends on d and the first alone depends on l.

## Coupled quadratic energy

Use a matrix Q with first block 1, no off-block terms, and remaining
block Q₅. The storage is half the quadratic form with blocks O/(A+m)
and S Q₅. The latter is symmetric. Its derivative together with the
first block gives (Qv)ᵀBv, see [join and row](lean/NetCubeRow.lean).
We prove

    −(Qv)ᵀBv − m W²/10⁸ ≥ 0.

Here is how to reconstruct Q. Start with the symmetric four-by-four
array on (Y,U,C,H) specified by [seed](lean/NetCube.lean). In its
off-diagonal entries only, multiply each column by the corresponding
diagonal entry of S. Choose the final column and row by requiring
symmetry of S Q₅ and Qν=η, where ν and the original left vector u
are the n and u of 347, and η is u with the U entry increased by d
times its Y entry. The W component of ν is −r−c, so first solve the
four scalar equations for the new column, then use symmetry to set
the bottom row and solve for the bottom-right entry. These formulas
also extend to the closed parameter cube.

Each entry of Q is [separately affine](lean/NetCubeAffine.lean) in
l,d,i,n. Crucially the Y row of Q is independent of d, and the X row
is fixed. Hence the [whole inequality](lean/NetCubeLines.lean) is
separately affine as well. It suffices to check 16 parameter vertices,
the three vertices of r',y'≥0 with r'+y'≤R, and the generators
(m,O)=(1,80),(0,1). See [inside](lean/NetCubeRegion.lean).

## Singular tests and uniformity

At (m,O)=(0,1) and (r',y')=(0,R), B is the map from 347 with its
Y row replaced by Y row minus d times U row. Thus Bν=0 and ηᵀB=0.
The quadratic form is unchanged by translation along ν, so one can
add W² at this vertex and recover the unaugmented inequality by
translating to W=0. See [quotient](lean/NetCubeShift.lean).

At the center, after this augmentation where applicable, all 96 forms
dominate 10⁻¹¹ times the squared Euclidean norm of v. Exact rational
square decompositions are in NetCubeGap0 through NetCubeGap7. The
[continuity argument](lean/NetCubeCont.lean) and the tube lemma on
the unit sphere give a [single neighborhood](lean/NetCubeAround.lean)
for these finitely many tests. Scaling the steady profile amounts to
dividing the current free regulator concentrations by the common scale
in B. Averaging the inequality under stationarity and using 312 gives
the [global result](lean/NetCubeGlobal.lean).

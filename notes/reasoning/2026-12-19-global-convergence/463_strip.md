# 463. Twelve Jacobians for a range of protein totals and growth rates

The [nine-matrix test](462_gram.md) includes a state with neither form
of free regulator. When regulator is abundant this is impossible, since
binding consumes sensor. Also, a large initial phosphorylated fraction
can be irrelevant to recurrent dynamics. Both facts help narrow the test.

Fix positive rates, a positive sensor ceiling B, and numbers L,U with
L < U. Let Y be the undiluted set point. Choose

    H ≥ Y + (1 + CF/[B₁(D+F)] + O/(N+O)) B,

where B₁ denotes k 1, C,D,F denote k 2, k 3, k 4 and N,O denote k 9,
k 10. At a reference dilution d test the same positive form P at the
following twelve Jacobians, specified by the four binding reactants

    (a,p) ∈ {(0,0),(B,0),(0,B)},
    s ∈ {L,U},   y ∈ {0,H},   r = s − y.

Here s is the total free regulator, r free unphosphorylated regulator,
y free OmpR-P, a ADP-bound sensor and p phosphorylated sensor.
Use the two quadratic comparisons of [462](462_gram.md) at each vertex.
The scalar and linear functional can vary by vertex.

**Theorem.** If these tests pass, global asymptotic stability holds
simultaneously for all positive totals and nonnegative dilution satisfying

    E ≤ B,    R − E ≥ L,    R ≤ U,    m ≥ d.

At positive growth allow all nonnegative starts. At zero growth require
R > Y, the prescribed totals and exclusion of the absorbing corner.
See [twelve_modes](lean/NetSlowCoreBoundaryGramShift.lean).

## Proof

On failure take the minimal invariant set on the basin boundary carrying
the transverse moment law. The [integrator bound](lean/NetSlowCoreMobile.lean)
gives y ≤ Y + (1 + CF/[B₁(D+F)] + O/(N+O)) (a+z+t+h) ≤ H
there. Thus [core_planes](lean/NetSlowCoreBoundaryGramCore.lean) only
needs contraction on the part of the pool below the ceiling. No time of
entry or forward invariance of this region is required.

Both complexes bind one molecule of each protein, so R − E ≤ s ≤ R.
The Jacobian depends affinely on (a,p,s,y). The triangle a+p ≤ B and
the rectangle for (s,y) give [twelve vertices](lean/NetSlowCoreBoundaryGramTwelve.lean)
by [successive interpolation](lean/NetSlowCoreBoundaryGramStrip.lean).
Relaxation may include unphysical vertices if H > L.
Finally increasing dilution from d to m subtracts exactly
4(m−d)q(f)q(v) from the plane slope because the Jacobian changes by
−(m−d) times the identity. Thus the common metric persists for all
higher growth rates. This theorem does not assert that such a metric
always exists.

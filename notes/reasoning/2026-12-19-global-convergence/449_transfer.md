# The phosphotransfer complex alone detects convergence

[Transfer.limit](lean/NetSlowCoreBoundaryTransfer.lean) proves the c case
of [34](34_any_species.md) in Lean by a time-domain argument. At any
positive rates and totals, with nonnegative growth and admissible starts
(supercritical at zero growth), existence of a limit of the donor–OmpR
complex c forces convergence to the positive equilibrium.
[Transfer.uniform_readings](lean/NetSlowCoreBoundaryTransferTest.lean)
also gives the compact-range late finite comparison theorem of
[448](448_partial_readout.md) for c alone. This extends detection to a
transient precursor of phosphorylation, without assuming that an assay
can resolve free or bound phosphorylated OmpR. No sampling time or
resolution for a real assay is inferred.

Suppose c is constant on a minimal invariant set witnessing failure.
Write d=r', Jc for transfer flux, Q=(J+m)c−mR and B₀=O+m. Then
d=Oh−mr−Q=B₀h+my−Jc. Somewhere d<0, since otherwise recurrence
forces r constant and hence h constant, contradicting strict crossings.
Thus c>0. At the minimum of y its balance gives y>0. The affine
Y=B₀(y+h)/O−Jc/O=y+d/O has its minimum at maximal r, where d=0,
so Y>0 throughout. See [falling](lean/NetSlowCoreBoundaryConstant.lean)
and [positive](lean/NetSlowCoreBoundaryBaseline.lean).

The [removal estimate](lean/NetSlowCoreBoundaryReleaseODE.lean) is

    V = O(y−Y+Y log(Y/y)) − (B₀+N)/B₀ (OJc/B₀ log Y + mr)
    V' ≤ K a d − N d²/(B₀ y).

Indeed Y'=−B₀d/O and d log(Y/y)≥0. For the opposite bound set
b=B/A, f=BD/(AC), P=diag(1/A,b/C,f/F) and use the symmetric matrix
H with quadratic form v₀²+b(v₁−v₀)²+f(v₂−v₁)². Let e be the first
basis vector. In [cumulative coordinates](lean/NetSlowCoreBoundaryTriODE.lean)

    v = O(a+h, a+h+z, a+h+z+t)
    L = H⁻¹(Q, P₁₁ O(mE+Jc), P₂₂ O(mE+Jc))
    P v' = e(d+mr) − Hv − mPv + HL.

Consequently u=H⁻¹(er−Pv) satisfies w=u'=v−mu−L and
Pw'=ed−Hw−mPw. The [quadratic bound](lean/NetSlowCoreBoundaryTriBound.lean)
uses

    U = −wᵀPw/2 + m(u₀r−uᵀHu/2−m uᵀPu/2−uᵀPL) + (L₀−Q)r − mr²/2
    U'−Oad = (w₀−d)²+b(w₁−w₀)²+f(w₂−w₁)²+2m wᵀPw ≥ 0.

Thus KU−OV is nondecreasing and strictly increasing at any point with
d≠0. [Recurrence](lean/NetSlowCoreBoundarySupplyTest.lean) forces it
constant, a contradiction. This avoids invariant probability measures
and Fourier analysis. The calculation uses constancy of c throughout.

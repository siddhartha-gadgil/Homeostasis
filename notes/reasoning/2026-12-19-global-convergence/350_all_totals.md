# 350. A globally stable profile for every pair of protein totals

**Theorem.** For positive E,R,m let s=min(E/22,R/800). In species order
(a,z,t,P,r,c,y,h), take

    (s,2s,5s,E−12s,3R/4−3s,3s,R/4−s,s).

This positive profile has totals E,R and pooled phosphorylated fraction
(y+h)/R=1/4. For every positive rate vector making it steady it is globally
asymptotically stable with attraction uniform on compact sets of nonnegative
starts. One can prescribe arbitrary positive A,D,I,N,O and use the six
balance equations of [343](343_profile.md) to obtain such rates.
See [stable and any_totals](lean/NetRatioCubeTotals.lean).

**Interpretation.** Even when EnvZ is arbitrarily scarce compared with
OmpR, a fixed partition of the sensor can support globally stable
quarter phosphorylation. The fraction of regulator in complexes is
4s/R and tends to zero in this limit. The rate vector generally changes
with the totals. The conclusion leaves open the response to changes in
abundance at fixed rates and stability of other profiles.

## Proof

For s=R/800 use [349](349_unbounded_donor.md). Otherwise s=E/22.
In units of s the profile is

    (1,2,5,10,600L−3,3,200L−1,1),    L=R/(800s) ≥ 1.

Use the deviations of [348](348_profile_only.md), dividing the pooled
regulator deviation W by L and the current free regulator levels r,y by L
so r+y≤800. Set M=mL, J=(O+200M)/3, F=(O+200M+13m)/5,
ℓ=A/(A+m), d=D/(D+F+m), f=(200L−1)/(200L),
i=1−f(J+m)/(J+I+m), n=1−f(O+m)/(O+N+m).
For v=(X,Y,U,C,H,W) the [scaled rows](lean/NetRatioCubeRow.lean)
of diag(O/(A+m),1−d,1,1−i,1−n,L)v′ are

    O[(1−ℓ/2)(Y−X)+ℓH−X]
    (F+m)[(5/2)(X−Y)+d(U−Y)]+(1−d)(JC−mY)
    F(Y−U)+JC−mU
    (J+m)/2000[−r(U+C)−10(W+200C)]
    (O+m)/200[y(X−H)+W−200H]
    JC−OH−M W.

For O≥80M use the [multiplier](lean/NetRatioCube.lean) constructed
as in 348. With z=1/L replace its last row by z times that row plus
(1−z)(0,0,0,0,0,(5/2−2ℓ)/600). This preserves the value on the null
direction (2,4,9,3,1,−600) and [restores symmetry](lean/NetRatioCubeScale.lean)
after row scaling. The negative pairing less M W²/10⁸ is separately
affine in ℓ,d,i,n,z and affine in r,y. For (m,M,O) use generators
(0,0,1),(0,1,80),(1,1,80) with coefficients O−80M,M−m,m.
The [288 checks](lean/NetRatioCubeBox.lean) cover 32 corners, three
regulator vertices and these three generators. At the first generator
and (r,y)=(0,800), translation along the null direction reduces the
test to W=0 as in 348.

For O≤80M take diagonal multipliers

    (24000 M/O,88,39,200J/(J+m),8000 M/(O+m),1).

Bound the mixed term (40M−O)HW above by M(W²+1600H²)/2.
This leaves dissipation M W²/2 and a five-variable form.
The [48 checks](lean/NetRatioCubeLow.lean) use endpoints of ℓ,d,
the same regulator triangle and (m,M,O)=(0 or 1,1,0 or 80).
In both regimes stationary averaging forces zero mean square W,
giving [global stability](lean/NetRatioCubeGlobal.lean) by the
previous stationary-measure criterion.

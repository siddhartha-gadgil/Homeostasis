# Slow transfer at zero growth without a reserve floor

[closed_uniform](lean/NetSlowCoreThinClosed.lean) proves the entire
closed case of [123](123_uniform_slow.md). For each P≥1 bounding
1/A,1/B,1/C,A/B,B/A,C/D,D/C,F,1/F,O,1/O there exists δ>0 such
that η=min(J,b(E+R)J/(I+J))<δ implies global asymptotic stability
for every E>0 and R>Y, where Y is the free OmpR-P set point.
Use the prescribed totals and exclude the absorbing corner.
There is no lower bound on equilibrium availability of ADP-bound
EnvZ. Nucleotide exchange speeds may increase independently, and
the dissociation rate N of the removal complex is unrestricted.
A common cutoff implies neither uniform adaptation times nor a
physiological estimate of the cutoff.

## Four cumulative sensor peaks

Suppose a failure, fix a small d>0 depending only on P, and require
η≤d. By [388](388_thin_failure.md) with an enlarged window, we may
require Z=a+z+t+h≤dY on every admissible compact core. Let M be the
maximum of the sum of absolute deviations from equilibrium of
a,z,t,h,y. Write H,X,V,U for the respective maximum absolute deviations
of h, a+h, a+h+z, Z. The flux deviation is bounded by ηM.
At peaks the [four inequalities](lean/NetSlowCoreThinCumulative.lean)
give, writing K for removal association,

    (N+O)H ≤ KY(X−H)+KdYM,
    A(X−H) ≤ B(V−X),
    C(V−X) ≤ D(U−V)+ηM,
    F(U−V) ≤ ηM.

The last three give X,V,U≤H+spanCost(P)ηM, where
spanCost(P)=P+(1+P)(P+P²). Since KY≤P⁴(N+O), all four are
bounded by D₀=swingCost(P)dM with swingCost=(P⁴+1)spanCost+P⁴.
See [thin_swing](lean/NetSlowCoreThinSwing.lean).

## Recovering the output

The constrained integrator W of the closed system satisfies
W'=Kβa(y−Y) with β=O/(N+O). On the core a is positive. Thus
at both [extrema of W](lean/NetSlowCoreThinCritical.lean) one has
y=Y, which is also the equilibrium output. With ρ=CF/[B(D+F)]
and τ=D/(D+F), conservation gives the identity

    W+y−R = ρ(a+h)+(1−τ)(a+h+z)+τZ+(β−1)h.

Its right side varies from equilibrium by at most (1+factor)D₀,
where factor=1+ρ+β. The same bound therefore holds for W at its
extrema and hence everywhere. This bounds the output deviation by
2(1+factor)D₀. Differencing the cumulative sensor coordinates gives
a total sensor deviation at most 7D₀. Thus
[M≤(9+2factor)D₀](lean/NetSlowCoreThinReconstruct.lean).
Since factor is bounded in terms of P, choose d small to force M=0.
The transfer balance and conservation give equality in the remaining
coordinates. This excludes every nonsingleton core.

## Flux bounds also valid for positive growth

For later use let Q bound Z, u=y+h, j=Jc, L=bpr−Ic and
G=(F+O+m)Q. At a maximum of u−Z the balances imply
[m(E+u)≤(F+m)Q](lean/NetSlowCoreThinSupply.lean) throughout.
The net and delivered fluxes satisfy

    L'=br(Ft−L)+bp(Oh+m(u+c)−L)+I(j−L)−mL,
    c'=L−(J+m)c.

A negative minimum of L is impossible. At a maximum of c,
(J+m)c≤max L. At a maximum of L larger than G, one has r>0,
and the first term in L' is strictly negative while all others are
nonpositive. Hence [0≤L≤G and (J+m)c≤G](lean/NetSlowCoreThinPeak.lean).
Consequently |u'|, |c'|, |r'|≤G and |Z'|, |p'|≤2G. See the
[time estimates](lean/NetSlowCoreThinTime.lean). These estimates
allow positive growth. The exact recovery of y=Y at W extrema
above uses m=0.

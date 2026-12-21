# Matching catalytic removal at the equilibrium output

Use [252](252_residence.md) notation. Put S=z+t, U=p+c, P=y+h
at equilibrium. For all positive rates and dilution, global asymptotic
stability and uniform attraction on compact sets follow if

    R≥35E,   0.24R≤P≤0.30R,   99U≤S,   h≤0.018a.

The last two tests can be replaced by

    99 CF/(C+D+F+m) ≤ m+g(0.67R),   0.30kR ≤ 0.018Q

with g(r)=Jbr/(br+I+J+m), Q=N+O+m. Thus no ADP exchange rates
are explicitly required in the two kinetic comparisons. The output
range must still hold. The two tests are model hypotheses without
joint experimental confirmation. See `matched_global` and
`matched_test` in `EnvZDrivenMatchedGlobal.lean`.

## New identity

For instantaneous arguments v put X(v)=a(v)+h(v). Set

    n=Oh/(Bz),   γ=nB/C,   δ=n(A+m)/(ky),   f=F−γ(D+F+m).
    L(v)=U(v)+P(v)+γt(v)−nX(v)−δh(v).

Since δQ=O−nm, differentiation gives exactly

    L'=f t(v)−δk a(v)(y(v)−y)−m(U(v)+P(v)).

In particular ft=m(U+P), f>0, 0<γ,δ≤1. This choice of n,
different from the full supply ratio in 252, eliminates any forcing
by ADP displacement. Even a small a(v) leaves the catalytic term
opposing a free output deviation. See `matched_exists`.

## Peak argument

Use 252 if A≤D+F, and 246 if a≥2S. Otherwise 251's regulator
floor argument applies, since its fast side requires only the
weighted stock bound. Use X,H,Y,V,T for absolute peak deviations
of ADP stock, removal complex, donor, total output and ATP. Set

    l=max(1,n),    b₀=max(lH/(0.04S),2.1V/P).

Then la≤2S by nB≤C, Bz≥(A+m)a and Cz=(D+F+m)t.
Also l(X−H)≤2Y by the unweighted estimate of 246 and the
residence estimate of 252 with w=1. See `Matched.weight`.

Suppose H>0. The donor argument of 246 only requires X−2Y≤0.04Sb₀,
which follows from H≤0.04Sb₀. Hence Y≤Ub₀, T≤0.19tb₀ and
l(X−H)≤0.03Sb₀. At a complex peak,

    (Q+ka)lH ≤ kR 0.03Sb₀ + ka lV.

Use 7kR≤Q, lh≤0.036S and kaP=(Q+ka)h to get lH<0.04Sb₀.
Thus nX≤0.07Sb₀. See `relative_excess` and `matched_complex`.

If 2.1V≥Pb₀, choose an absolute peak of L−L*. The correction to
the output deviation is bounded by Y+T+H+nX at any point. Using
P≥8S at both ends gives |ΔP|≥0.30Pb₀ at that peak. With σ the
sign of ΔP, σΔy≥0 and σΔ(U+P)>0.19(U+P)b₀. The stationary
identity now contradicts ft=m(U+P). Both terms in the maximum
are strictly smaller than b₀. Thus H=0 and the earlier recovery
argument applies. See `Matched.output_bound` and `matched_fast`.

## Separation

The family in 252 with A=100, B=101.01 instead passes the new
kinetic test. Every admissible ρ in 252 is at most 0.32, so
z+ρt<99U. Both donor ratios to a and z and the original supply
ratio can diverge together. See `matched_family` and
`matched_unbounded` in `EnvZDrivenMatchedFamily.lean`.

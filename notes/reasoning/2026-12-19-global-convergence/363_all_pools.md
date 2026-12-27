# 363. Slow catalytic transfer across all regulator totals

[Lean theorem](lean/NetSlowCoreAllPools.lean). In the notation of
[361](361_slow_certificate.md), fix the seven rates A,B,C,D,F,N,O and
constants l,M>0. There is a δ>0 such that

    l ≤ bE ≤ M,      kE ≤ M,      J < δ

imply global asymptotic stability and uniform attraction on compact sets
at fixed parameters. All rates and totals are positive. Allow every U,R
and m>0 and every nonnegative initial state. For m=0 require R>Y and
the prescribed class excluding its absorbing state.

The same cutoff works as the dissociation rate U tends to zero, even
when the two protein pools match or the supply of unphosphorylated
regulator becomes limiting. At fixed sensor total and binding rates,
one can therefore vary regulator dosage without tuning the catalytic
cutoff. The result does not quantify settling times or guarantee a
particular output. Unlike [362](362_free_acceptor.md), it requires an
upper bound on bE. The informal convergence result of
[123](123_uniform_slow.md) still has broader parameter uniformity.

## Low growth

Write h₀=m+J and keep h for the removal complex. On a compact invariant
set in the stability criterion, define B₀=E−c+r=p+Z+r. At its minimum
the c and r equations give

    2bpr = (2U+J+m)c + Oh + m(R−r) ≥ h₀ c.

For any D₀>0 with 2D₀h₀≤1 and 4M D₀² h₀≤1, it follows that
[B₀≥D₀h₀E](lean/NetSlowCoreFloor.lean). Otherwise at the minimum
c>E/2 and p,r<D₀h₀E, contradicting the displayed inequality.

Suppose M h₀≤1. Use the second sensor weights T,g,d,f,V,w,W of
361. They depend only on the seven fixed rates since kH does.
The maximum of S gives S≤WV h₀ E everywhere using Jc≤JE. Hence
[Z≤C₀ h₀ E](lean/NetSlowCorePool.lean) with C₀=WV/T. Taking
D₀=C₀+2q₀/l for a fixed q₀>0 gives b(p+r)≥2q₀h₀ throughout.
Neither p nor r individually needs a positive uniform lower bound.

Use the [projection](lean/NetSlowCoreAnyLow.lean) from 361, setting

    Q=1/(2W),   T₀=(4V+2(2w+f)MC₀)/Q,   q₀=8+4T₀O/T,
    λ=T₀h₀,     s=λ/2,                  q=q₀h₀.

In addition to the three smallness inequalities above require λ≤T and
q≤Q. The [window](lean/NetSlowCoreWindow.lean) is thus h₀≤ε with

    ε=min(1/M, 1/(2D₀), 1/(4M D₀²), T/T₀, Q/q₀).

At the positive gap maximum use the stronger fixed damping Q in
the sensor branch. Indeed 2VJ≤Qs and 2(2w+f)ka≤Qλ, so its support
has shifted derivative at most −QD where D is the pair norm of 361.
The pooled output costs at most qD/2 since 4λJ≤qs and 4λO≤qT.
In the complex branch [average both expansions](lean/NetSlowCoreComplex.lean)
of the product difference, giving the binding coefficient
b(p₁+r₁+p₂+r₂)/2≥2q. The forcing consumes at most half of this
because s=λ/2. This leaves shifted derivative at most −qD. The
projection and singleton conclusion follow as before.

## Joining the two ranges

Set q₁=min(1,ε/2). For J<q₁ and m≤q₁ the low growth proof applies.
For m≥q₁ use the high supply weights of 361, denoting the largest
weight by K. Now ka+m≥q₁ directly and the equilibrium output balance
gives q₁y*≤JE. Thus [the five-coordinate estimate](lean/NetSlowCoreAnyHigh.lean)
applies for MJ(2f+1)≤q₁ and K(V+K)J<q₁ min(T,f).
Take δ to be the minimum of q₁ and these last two upper bounds for J.

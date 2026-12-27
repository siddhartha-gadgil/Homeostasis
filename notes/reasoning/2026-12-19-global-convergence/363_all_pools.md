# 363. Slow catalytic transfer across all regulator totals

[Lean theorem](lean/NetSlowCorePoolBox.lean). In the notation and time
units of [361](361_slow_certificate.md), fix compact positive ranges for
A,B,C,D,F,N,O and M>0. There is a δ>0 such that

    kE ≤ M,      J < δ min(1,bE)

imply global asymptotic stability and uniform attraction on compact sets
at fixed parameters. All rates and totals are positive. Allow every U,R
and m>0 and every nonnegative initial state. For m=0 require R>Y and
the prescribed class excluding its absorbing state.

The same cutoff works as dissociation U tends to zero, even when the
two protein pools match or unphosphorylated regulator becomes limiting.
The association rate b can grow without bound. At small bE the
criterion requires catalysis to slow in proportion to the maximum
binding rate per free acceptor. Thus at fixed sensor total and binding
rates, regulator dosage can vary without tuning the catalytic cutoff.
The theorem gives neither uniform settling times nor a specified output.
The excess test of [362](362_free_acceptor.md) can allow bE to vanish
at fixed J when regulator is abundant. The informal convergence result
of [123](123_uniform_slow.md) has broader parameter uniformity.

## Low growth

Set l=min(1,bE), u=l/(bE), h₀=m+J and keep h for the removal complex.
On a compact invariant set in the stability criterion minimize

    B₀ = p+r+uZ = uE+(1−u)p+r−uc.

At the minimum, if p≤c then R−r≥c≥p. Differentiation gives

    2bpr = u h₀ c + 2Uc + (1−u)Ft + Oh + m(R−r−(1−u)p) ≥ u h₀ c.

For D>0 with 2D h₀≤1 and 4l D² h₀≤1 the
[minimum estimate](lean/NetSlowCoreFloor.lean) is B₀≥D h₀ E u.
Indeed otherwise B₀≥u(E−c) forces c>E/2, so p≤c. Both p and r
are less than D h₀ E u. The displayed inequality would then require
4bEu D² h₀>1. Weighting Z by u keeps bEu bounded even at fast binding.

For M h₀≤1 use the second sensor weights T,g,d,f,V,w,W of 361.
They depend only on the seven fixed rates since kH does.
The maximum of S gives S≤WV h₀ E everywhere using Jc≤JE. Hence
[Z≤C₀ h₀ E](lean/NetSlowCorePool.lean) with C₀=WV/T. Take
D₀=C₀+2q₀ for fixed q₀>0 and D=D₀/l. Then
b(p+r)≥l(D−C₀)h₀≥2q₀h₀ throughout, with no lower bound needed
on either reactant individually.

Use the [projection](lean/NetSlowCoreAnyLow.lean) from 361, setting

    Q=1/(2W),   T₀=(4V+2(2w+f)MC₀)/Q,   q₀=8+4T₀O/T,
    λ=T₀h₀,     s=λ/2,                  q=q₀h₀.

Require λ≤T and q≤Q as well. All the smallness inequalities hold
in the [window](lean/NetSlowCoreWindow.lean) h₀≤εl with

    ε=min(1/M, 1/(2D₀), 1/(4D₀²), T/T₀, Q/q₀).

At the positive gap maximum use the stronger fixed damping Q in
the sensor branch. Indeed 2VJ≤Qs and 2(2w+f)ka≤Qλ, so its support
has shifted derivative at most −Q times the pair norm.
The pooled output costs at most q/2 times that norm since 4λJ≤qs
and 4λO≤qT. In the complex branch
[average both expansions](lean/NetSlowCoreComplex.lean) of the product
difference, giving the binding coefficient b(p₁+r₁+p₂+r₂)/2≥2q.
The forcing consumes at most half of this because s=λ/2. This leaves
shifted derivative at most −q times the norm. The projection and
singleton conclusion follow as before.

## Joining the two ranges

Set q₁=min(1,ε/2). For J<q₁l and m≤q₁l the low growth proof applies.
For m≥q₁l use the high supply weights of 361, denoting the largest
weight by K. Now ka+m≥q₁l directly and the equilibrium output balance
gives q₁l y*≤JE. Thus [the five-coordinate estimate](lean/NetSlowCoreAnyHigh.lean)
applies for MJ(2f+1)≤q₁l and K(V+K)J<q₁l min(T,f).
The [explicit cutoff](lean/NetSlowCoreAllPools.lean) for J/l is the
minimum of q₁ and these last two upper bounds for J/l. Its
[continuity](lean/NetSlowCoreWindowCont.lean) yields a common positive
minimum after normalizing the other four rates to one as in 361.

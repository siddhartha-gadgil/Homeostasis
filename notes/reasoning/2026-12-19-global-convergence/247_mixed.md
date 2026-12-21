# 247. Matching supply and transfer at arbitrary donor fraction

Use the notation of [246](246_cascade.md), and write G=S+U, X=a+h,
d=D+F+m, γ=F/d, n=Cγ/B, Q=N+O+m, β=O/Q. Here B denotes the
ADP association rate. Use unmarked values for equilibrium, e.g. G,
and write G(x) for instantaneous values.

**Theorem (mixed_global).** For positive kinetics and growth,

    R≥35E,   0.24R≤P≤0.30R,   E≤1.01a,   n≥500

suffice for global asymptotic stability from all nonnegative starts,
with uniform attraction on compact initial sets for fixed parameters.
The abundance and output ranges are motivated by separate experiments.
The other two inequalities describe extreme ADP occupancy despite
strong competition from productive ATP capture. They are hypotheses,
without joint experimental verification. The result permits unrestricted
U/S. The small pool outside ADP can hold predominantly phosphorylated
donor. The result does not imply significant donor relative to E.

## Matched observables

Let j=J/(br+I+J+m), g=jbr, θ=U/G, l=(1−θ)F/(C+d), w=Cl.
Then (m+g)U=Ft, θ(m+g)=w and wG=Ft. In the following formulas
on the right, species have their instantaneous values except in
coefficients. Write Δr=r(x)−r.

    Z=θ(U−jc)+(γ−l)t−nX
    W=P−βh+(1−θ)U+θjc+lt
    Z'=n[(A+m)a+mh]−wG−θjb p Δr
    W'=wG+θjb p Δr−m(U+P)−βk a y.

These identities match supply and transfer at a single rate w. They
retain the sign of the free regulator error.

If O≤nm, then 25Oh≤Jc by h,U≤0.01a and
Ft=n[(A+m)a+mh]=Jc+mU. Apply [231](231_flux.md).
Otherwise take δ=(O−nm)/Q and use the high balance H of
[244](244_twin.md). At a maximum v of H, y(v)≤0.4R since
a(v)≤E≤1.01a. Now y(x)≤H(x)−Z(x)≤y(x)+E.
Thus at a maximum u of Z, y(u)≤0.4R+E, r(u)≥0.70r.
The stationary Z equation implies

    0.70wG(u)≤n(A+m)X(u)≤1.01wG.

Hence G(u)≤1.46G. Since 0≤Z(x)+nX(x)≤G(x), maximality yields
n[G(x)−G(u)]≤G(u). Thus G(x)≤1.5G throughout the compact core.

## Parallel feedback

Write X₀,T,Y,V,C₀,H₀ for absolute peaks of ΔX, Δt, ΔU, ΔP, Δc, Δh.
Set L=br+I+J+m, K=C+d, f=FC/K. The donor deviation u=ΔU
has two negative feedback terms v=JΔc and z=−FΔt,

    u'=−mu−v−z,   v'+Lv=Jbr u+Jbp Δr,   z'+Kz=FC u+FC ΔX.

For W₀≥p(x)|Δr|/r the two forcing bounds after division by L,K are
gW₀ and fX₀. As 4Jbr≤L² and 4FC≤K², the tracking bounds of
EnvZFilterPair give |v−gu|≤gW₀+D₀/4 and |z−fu|≤fX₀+D₀/4
where D₀=mY+max|v|+max|z|≤(m+g+f)Y+gW₀+fX₀.
At the peak of u this gives

    (m+g+f)Y≤3(gW₀+fX₀).

This comparison does not divide the donor amount by S.

## Strict peak improvement

Take the least radius b₀ with

    X₀≤0.8Gb₀,   V≤Pb₀,   C₀≤5Gb₀,   H₀≤0.02ab₀.

Suppose b₀>0. Then |Δr|≤V+C₀≤0.44rb₀, so W₀=0.66Gb₀ suffices.
Thus Y≤3Gb₀ and C₀,T≤4Gb₀. At the removal peak,
QH₀≤kRX₀+kaV, hence H₀<0.02ab₀ by kay=Qh and y≥0.99P.

At the absolute peak of ΔZ,

    [w+n(A+m)]|ΔX|≤nA H₀+θjb p |Δr|≤0.68wGb₀.

The correction |ΔZ+nΔX|≤Y+C₀+T≤11Gb₀ costs at most 22Gb₀/n
in returning to the peak of ΔX. Thus X₀<0.8Gb₀.

If V≥Pb₀, then at the absolute peak of ΔW we have |ΔP|≥0.96Pb₀,
since |ΔW−ΔP|≤11Gb₀+0.02ab₀. Let s be the sign of ΔP there.
Then sΔr≤0, sΔ(U+P)>0.9(U+P)b₀, sΔy≥0.94Pb₀ and
sΔa≥−0.028ab₀, so sΔ(ay)≥0.8ayb₀ by y(x)≤R.
The signed stationary W equation now contradicts
wG=m(U+P)+βkay. All four inequalities improve strictly, impossible.
The usual recovery gives convergence.

## Separation

Let m=E=1, R=35 and 0<u≤0.0005. The equilibrium

    (0.993−2u,u,u,0.003,25.547,0.003,9.449,0.001)

with rates mixedRates has n=504.728, P=0.27R, Jc=1009.45 and
Oh=1000. The ratio U/S exceeds any given bound for suitable u.
The family varies the kinetics. It separates the hypotheses of 246
from this regime without estimating cellular rates.

## Lean

* [parallel_gain and parallel_stock](../../../LeanTheory/Design/EnvZDrivenParallel.lean)
* [mixing and identities](../../../LeanTheory/Design/EnvZDrivenMixed.lean)
* [Mix.reserve](../../../LeanTheory/Design/EnvZDrivenMixedReserve.lean)
* [band_of and Errors estimates](../../../LeanTheory/Design/EnvZDrivenMixedBox.lean)
* [Mix.stock_error](../../../LeanTheory/Design/EnvZDrivenMixedPeak.lean)
* [Mix.output_error](../../../LeanTheory/Design/EnvZDrivenMixedOutput.lean)
* [mixed_global](../../../LeanTheory/Design/EnvZDrivenMixedGlobal.lean)
* [mixed_family and mixed_unbounded](../../../LeanTheory/Design/EnvZDrivenMixedFamily.lean)

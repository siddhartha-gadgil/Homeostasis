# Combining production and transfer times

Use [264](264_weighted.md) notation. Assume positive rates and growth,
R≥35E, 0.24R≤P≤0.30R and 16h≤a at the positive equilibrium. Set
f=CF/(C+D+F+m), g(r)=Jbr/(br+I+J+m), d=g(r)+m, L=A+m.
Here r is equilibrium free OmpR. Since f(z+t)=d(p+c)=Ft,

    w=Ft/G=fd/(f+d),   1/w=1/f+1/d.

Global asymptotic stability with uniform attraction on compact sets
holds when 8w≤9L, with no competition test. For a rate criterion use
d=g(0.76R)+m in the comparison and 16k(0.30R)≤N+O+m in place of
the complex test. Indeed r≤0.76R. One can assess the two effective
times together even when neither step is slow on its own.
The rate and occupancy assumptions remain to be tested experimentally.

## Proof

Use the reductions, peaks and positive radius D₀ of 263. Put
Z=nL(X−H). Then

    Z≤f(Y−X),    Z≤JC₀≤g(r)(Y+D₀)≤d(Y+D₀),
    (d+f)Y≤2(dD₀+fX).

These follow from the nucleotide estimate of 262, transfer complex
equation and energy of 259. If f≤3d, then
(d+f)(Y−X)≤2dD₀+(f−d)X≤4dD₀. If 3d≤f, then
(d+f)(Y+D₀)≤3(d+f)D₀≤4fD₀. Thus always Z≤4wD₀.

Now n(X−H)≤4.5D₀ and na≤Ft/L≤1.125E. Hence naV≤0.855RD₀.
By 260 nH≤0.265(4.5+0.855)D₀. The nucleotide contrast costs at
most 4.5D₀+nH, so including Y costs less than 8D₀. The balanced
peak comparison of 263 with c=8 closes since 35E≤R.

## Separation

For 0<u≤0.01, E=m=1, R=35 and P=9.45 use
(a,z,t,p,r,c,y,h)=(u,.25−1.0625u,.25,.25,25.3,.25,9.45−.0625u,.0625u).
The rates seriesRates give Ft=20, Oh=10.05, A=17, f≥40,
g=39 and n=20/(18.0625u). Both branches exceed the individual
comparisons of 260 and 261 while competition diverges. Dilution
consumes less than half the supply, so the discount in 264 alone
cannot accommodate this limit. These rates are constructed.

See [series_bound and BalanceRow.series_stock](../../../LeanTheory/Design/EnvZDrivenSeries.lean)
and [competition_or_series, series_global, series_test and series_family](../../../LeanTheory/Design/EnvZDrivenFastCompetition.lean).

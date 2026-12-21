# 248. One sensor concentration at arbitrary kinetic rates

Use the notation of [247](247_mixed.md).

**Theorem (tight_global).** With arbitrary positive kinetics and
growth, global asymptotic stability from all nonnegative states
with compact-uniform attraction follows if

    R≥35E,    0.24R≤P≤0.30R,    E≤1.0005a.

The last test is a single sensor fraction a/E≥2000/2001, where
a denotes ADP-bound EnvZ outside the removal complex. It requires
extreme sequestration. The separate abundance and phosphorylation
measurements do not establish it. This condition dispenses with
the kinetic comparison in 247 and any separate donor partition
measurement. No inference about actual cellular occupancy follows.

## Intermediate competition

Take n≤500 by 247. If α≤2 use [230](230_catalysis.md).
Otherwise αa≤na+t yields n≥1.99. If O≤nm apply 231 as in 247.
In the remaining range the stock proof of 247 gives
G(x)≤2.2G, since 1.46(1+n)≤2.2n.

Take v=0.008 when n≤25 and v=0.09 above 25. Use the least b₀
bounding the absolute deviations of X,P,c,h respectively by

    Gb₀,    vPb₀,    5Gb₀,    0.001ab₀.

If b₀>0 then |Δr|≤0.041rb₀, improved to 0.0037rb₀ at v=0.008.
Use p(x)≤2.2G in 247. Parallel feedback gives Y≤3Gb₀ and
C₀,T≤4Gb₀. As before QH₀≤kRX₀+kaV so H₀<0.001ab₀.
For n≥25 the ΔZ peak gives |ΔX|≤0.1Gb₀ there, since
0.001+2.2·0.041<0.1. Add at most 22Gb₀/n to get X₀<Gb₀.

## Open sensor return

For n≤25 use W₀=2.2G·0.0037b₀. At the free sensor and ATP peaks,
with Z₀ the peak of |Δz|,

    (B+C+m)Z₀≤A(X₀+H₀)+DT+JC₀,    dT≤CZ₀.

By the transfer comparison JC₀≤g(Y+W₀) and
(m+g)Y≤FT+gW₀. Eliminate the returning flux to get

    BZ₀≤A(X₀+H₀)+2gW₀,    FT≤nBZ₀.

Hence (m+g)[Y−(2n+1)W₀]≤nA(X₀+H₀).
Use nAa≤Ft=(m+g)U to conclude

    a[Y−(2n+1)W₀]≤U(X₀+H₀).

This gives Y≤0.42Gb₀, so (a+S)(X₀−2Y)≤SH₀ from 245
implies X₀<Gb₀ also in this range.

## Common output bound

If V≥vPb₀ use H=U+P+γt−nX−δh from 244. At the absolute peak
of ΔH the correction from ΔP costs at most
2[(7+n)G+0.001a]b₀ including the return to the output peak.
Since G≤0.0005a and P≥8.4a, both ranges give |ΔP|≥0.003Pb₀ there.
Let s be the sign of ΔP. Then sΔy≥0, sΔa≤0.0015ab₀ and
sΔ(U+P)>0.0015(U+P)b₀. But subtracting stationary H balances,

    m(U+P)sΔa = ma sΔ(U+P) + δk a(x)a sΔy.

This contradiction finishes the strict improvements and convergence.

## Separation

For every n>0 and 0<u≤0.00005 take m=E=1, R=35 and

    (0.9997−2u,u,u,0.0001,25.5499,0.0001,9.4499,0.0001).

The rates tightRates give P=0.27R, Oh=n+1 and loadRatio=n.
At any fixed n the ratio U/S is unbounded. The example permits
continuous variation of competition at fixed concentrations.

## Lean

* [Mix.general_reserve](../../../LeanTheory/Design/EnvZDrivenMixedReserve.lean)
* [Mix.return_gain](../../../LeanTheory/Design/EnvZDrivenMixedReturn.lean)
* [small_of, Tight.donor, Tight.removal, Mix.slow_stock](../../../LeanTheory/Design/EnvZDrivenTight.lean)
* [Mix.middle_stock and Mix.high_error](../../../LeanTheory/Design/EnvZDrivenTightPeak.lean)
* [tight_global](../../../LeanTheory/Design/EnvZDrivenTightGlobal.lean)
* [tight_family and tight_unbounded](../../../LeanTheory/Design/EnvZDrivenTightFamily.lean)

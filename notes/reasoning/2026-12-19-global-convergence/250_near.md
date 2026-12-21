# 250. Joint control of the removal complex and active sensor

Use [249](249_passage.md) notation. G=z+t+p+c, X=a+h, U=p+c,
P=y+h at equilibrium. Use arguments x to mark instantaneous values.

**Theorem (near_global).** For all positive kinetics and growth,

    R≥35E,    0.24R≤P≤0.30R,    E≤1.06a

suffice for global asymptotic stability from every nonnegative start
with uniform attraction on compact sets. The hypothesis on ADP-bound
EnvZ outside the removal complex is a/E≥50/53. It permits six times
as much remaining sensor relative to a as [249](249_passage.md) and
120 times as much as [248](248_tight.md). This still requires about
94.34 percent occupancy. No claim of experimental validation is made.
The donor-to-supply split and relative rate constants are unrestricted.

## A stock ceiling valid on both sides of O=nm

Use 230 if α≤2 or O≤15m, since 16h≤a. Henceforth n≥1.94
by αa≤na+t. Take δ=max(0,(O−nm)/Q) in the high observable

    H=U+P+γt−nX−δh.

At its maximum v, y(v)≤1.13(U+P). Indeed if O≥nm then

    H'=[n(A+m)−δk y(x)]a(x)−m(U(x)+P(x)).

If y(v)>y compare the stationary identity with equilibrium using
a(v)≤1.06a. Otherwise the bound is immediate. For O≤nm,

    H'=n(A+m)a(x)+(nm−O)h(x)−m(U(x)+P(x)).

Now n(A+m)a≤m(U+P) and X(v)≤1.06a give the bound directly.

At a maximum u of the matched observable Z of 247,
y(u)≤y(v)+E by 0≤H−Z−y(x)≤E. Thus r(u)≥0.85r, using
R≥35E, P≤0.30R and U≤0.06a. As in 247,

    0.85wG(u)≤n(A+m)X(u)≤1.06wG.

Thus G(u)≤1.25G, G(x)≤1.25(1+1/n)G≤1.9G.
For n≥15 this improves to G(x)≤1.34G.

## Common relative bounds

Take the least b₀ satisfying

    X₀≤0.68Gb₀,    V≤Pb₀,    C₀≤5Gb₀,    H₀≤1.25hb₀.

Suppose b₀>0. Then |Δr|≤0.45rb₀. Use 1.9·0.45<1 and the
parallel estimate in 247 to get Y≤3Gb₀ and C₀,T≤4Gb₀.
Since X₀≤0.041ab₀, QH₀≤kRX₀+kaV, kay=Qh and y≥0.99P
imply H₀<1.25hb₀. In particular X₀+H₀≤0.075ab₀ by G+h≤0.06a.

When n≤15, O≥nm. If V≥0.5Pb₀ then at the absolute peak of ΔH
one has |ΔP|≥0.21Pb₀ by the two corrections, each bounded by
[(7+0.68n)G+1.25h]b₀. With s the sign of ΔP, sΔy≥0,
sΔa≤0.075ab₀ and sΔ(U+P)>0.075(U+P)b₀. The stationary identity
of 248 is impossible. Thus V<0.5Pb₀ and |Δr|≤0.23rb₀ in this range.

## Shared error budget at n≥15

At the maximum of the removal complex, h(x)≤kRE/Q≤4.5h.
Consequently a(x)≥a−0.34G−3.5h on the core.

If V≥Pb₀ use the absolute peak of ΔW from 247. There, with s
the sign of ΔP,

    sΔP≥(P−22G−2.5h)b₀≥0.8Pb₀,
    sΔy≥(P−22G−3.75h)b₀,   sΔa≥−0.075ab₀.

Use both sides of a−0.34G−3.5h≤a(x)≤1.06a:

    a(x)(P−22G−3.75h) ≥ aP−(0.34G+3.5h)P−1.06a(22G+3.75h)
                       ≥ 0.76aP.

For the last line, P≥8.4a makes each loss coefficient at most 4P,
and G+h≤0.06a bounds their sum with the actual pool weights.
Thus sΔ(ay)=a(x)sΔy+y sΔa≥0.68ayb₀. Also sΔr≤0 and
sΔ(U+P)>0.7(U+P)b₀. The signed residual equation at stationarity
contradicts X₀≤0.68Gb₀ since wG=m(U+P)+βkay.

Finally in both regimes p(x)|Δr|≤0.604Gb₀r since
1.34·0.45 and 1.9·0.23 are smaller than 0.604. The passage bound
of 249 yields X₀≤0.679Gb₀. All four bounds improve strictly.

## Separation

For E=m=1, R=35, n>0 and 0<u≤0.0005 take

    (0.945−2u,u,u,0.0175,25.5325,0.0175,9.43,0.02).

The rates nearRates yield P=0.27R, Oh=n+1, loadRatio=n and U/S
unbounded for every fixed n. Both comparisons with sensor pools in
246 fail and E>1.01a. This is a mathematical family with variable rates.

## Lean

* [Mix.cap, Mix.near_reserve](../../../LeanTheory/Design/EnvZDrivenNearReserve.lean)
* [Near.band_of, Errors and Band.lower](../../../LeanTheory/Design/EnvZDrivenNearBox.lean)
* [Mix.near_high](../../../LeanTheory/Design/EnvZDrivenNearHigh.lean)
* [Mix.near_output](../../../LeanTheory/Design/EnvZDrivenNearOutput.lean)
* [near_global](../../../LeanTheory/Design/EnvZDrivenNearGlobal.lean)
* [near_family and near_unbounded](../../../LeanTheory/Design/EnvZDrivenNearFamily.lean)

**Corollary (partition_free).** In the same abundance and output band
a different sufficient condition is 34h+350U≤a. No comparison of a
with total enzyme or of U with free plus ATP-bound sensor is required.
If 20U≤S apply 246 since 34(h+2U)≤a. Otherwise E−a≤h+21U≤0.06a.
See [partition_free](../../../LeanTheory/Design/EnvZDrivenSplitFree.lean).

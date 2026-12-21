# 242. Relative donor error at either nucleotide ordering

Use the positive rates, growth, equilibrium and notation of
[241](241_joint.md). Set L=h+2U at equilibrium.

**Theorem.** Global asymptotic stability with compact-uniform attraction
of all nonnegative starts follows from

    R≥35E,   P≤0.30R,   W≤1.8a,   αW≤0.29R,
    60L≤S,   8RL≤aP.

As before W can be E or E B(Q+kR)/[(B+m)(Q+kR)+AQ]. There is
no ordering of ADP release relative to ATP exit, no direct growth
comparison with catalytic turnover, and no ordering of donor and
removal occupancies. The two comparisons involving L now require
small combined occupancy. These are assumptions beyond the
separately reported abundance and output ranges.

## Proof

Use the same free regulator floor and peak notation as in 241.
Take B₀=max(H/h,2V/P), so H≤hB₀ and 2V≤PB₀.
The nucleotide cancellation of [216](216_transit.md) gives
X₀≤H+2Y for all rates. With q=U/S and 100U≤r the transfer
estimates of 241 now give

    W₀ ≤ UB₀/2 + 0.02 C₀ + q(X₀+Y),
    C₀ ≤ Y+W₀,    3Y ≤ 5[q(X₀+Y)+W₀].

If Y>UB₀ then q(X₀+Y)≤(h+3U)Y/S≤0.025Y.
The inequalities yield a contradiction, so Y≤UB₀ and X₀≤LB₀.
Apply brake_radius with LB₀. Write b=βka and f=Ft/S.
Using 280L≤P, Oh≤by and Ft=m(P+U)+Oh gives

    2(2f+2βkR+2m+4b)L < (m+b)P.

Thus if H>0 then 2V<PB₀ and H=hB₀. At the signed removal peak

    (Q+ka)H ≤ kR LB₀ + ka V.

But 4kRL≤Qh by 8RL≤aP and kay=Qh. Together with
2V<PB₀ this contradicts the peak inequality. Hence H=0
and the usual recovery finishes.

## A family with two unbounded ratios

For m=0.001, E=1, R=35, 0<u≤0.001, A≥0.25 take

    (a,z,t,p,r,c,y,h)=(0.6,0.198,0.2−u,0.001,25.549,0.001,9.45−u,u).

The rates relativeRates realize P=0.27R, Oh=1, D+F<7.
Both U/h and A/(D+F) can exceed any prescribed bound simultaneously.
In particular 3U≤h from 241 fails throughout. The example changes
several rates. Its interpretation is conditional on model kinetics.

## Lean

* [relative_stock and relative_global](../../../LeanTheory/Design/EnvZDrivenRelative.lean)
* [relative_pools, relative_total and relative_fraction](../../../LeanTheory/Design/EnvZDrivenRelativePools.lean)
* [relative_family and relative_unbounded](../../../LeanTheory/Design/EnvZDrivenRelativeFamily.lean)

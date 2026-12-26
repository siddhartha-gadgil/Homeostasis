# Simultaneously fast ATP production and transfer

Use [262](262_return.md) notation with positive rates and dilution m,
R≥35E and 0.24R≤P≤0.30R at equilibrium. Put n=CF/[B(D+F+m)].

**Theorem.** Global asymptotic stability, including attraction
uniform on compact sets of nonnegative starts, follows from

    16h≤a,    5nE≤R.

One may use 16k(0.30R)≤Q instead of the first comparison. At R=35E
the second allows n≤7. This measures productive ATP capture relative
to ADP capture. Neither transfer nor ATP throughput need be slow
compared with ADP release. The abundance and phosphorylation studies
motivate the band separately. The two tests need experimental validation.

## Estimates independent of the competition ceiling

Use 230, 260 and 262 to leave A≤D+F, g≥A, O≥15m and n≥1.75.
With the peaks of 260 and radius d₀=max(X,E(V+C₀)/r), take d₀>0.
By 259, Y≤2d₀ and T,C₀≤3d₀. By 260 the removal peak H≤0.4d₀,
since if larger it is at most 0.265(0.6+0.76)d₀.
Hence n(d₀−H)≥d₀.

Choose positive roots ρ,σ with sum br+I+J and product Jbr.
Then ρ≥g≥A. Write p₀=ρ/(br), so J=p₀(br+I+J−ρ).
Put L=A+m, λ=(D+F−A)/(D+F+m), γ=F/(D+F+m). Use the
instantaneous deviations and forcing e of 261 and define

    Z=γΔt−nΔ(a+h),   W=Z+λu,    W₀=W−λp₀Δc.

The contrast equation Z'=−(D+F+m)Z−n(D+F−A)Δ(a+h)−nAΔh
gives |Z|≤λnd₀+(1−λ)nH≤(n−1+λ)d₀.
The choice of root gives exactly

    W₀'=−(m+ρ)W₀+(ρ−A)Z−λρe−nAΔh,
    p₀W'=−(p₀L+J)W+JW₀+p₀λAu−p₀nAΔh.

As |e|≤d₀, nH≤(n−1)d₀, first W₀ and then W are bounded in
absolute value by (n−1+2λ)d₀ at their separate peaks. Adding
(1−λ)u gives |Z+u|≤(1+n)d₀. At X=d₀ the stock equation of
261 would imply LX≤AH since |Z|≤nX and Cγ=nB, impossible.
These conclusions have used no upper bound on n.

## Closing the output estimate

Let c=max(5,1+n). In 254's balanced correction the two terms
before interpolation cost at most 5d₀ and (1+n)d₀.
At a stationary balance the output deviation is at most 3d₀.
Thus V≤(3+2c)d₀+2δH. Since cE≤E+R/5 and
δE≤E+(E+0.30R)/15, we obtain

    E(V+C₀)≤[(6+2c)E+0.8δE]d₀<rd₀.

This rules out positive radius. The reconstruction is as in 260.

## Separation and Lean

For E=m=1, R=35, 0<u≤0.003 take
(a,z,t,p,r,c,y,h)=(0.942−4u,u,u,u,25.55−u,u,9.392,0.058).
The rates competitionRates give n=7, A≤4, f=31/(2u) and
g=(31−2u)/(2u). Both ratios to A simultaneously exceed any
prescribed bound. The occupancy passes 16h≤a even though the
kinetic substitute fails. The family varies the kinetics.

* [Root selection, contrast and transfer estimates](../../../LeanTheory/Design/EnvZDrivenFastReturn.lean)
* [competition_global, competition_test, competition_family and competition_unbounded](../../../LeanTheory/Design/EnvZDrivenFastCompetition.lean)

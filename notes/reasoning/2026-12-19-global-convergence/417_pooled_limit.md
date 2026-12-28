# Five equations with bounded coefficients at all transfer speeds

[limit_system](lean/NetSlowCoreAbundantSystem.lean) strengthens
[416](416_escape.md). Under the same hypothesis of failures at
simultaneously arbitrarily high R/E and removal binding KE, the
nonzero normalized path satisfies the graph constraint, both homogeneous
conservation laws and the following equations. Use lower-case species
for normalized deviations, H=p+c, s=∂+m and write

    ℓ=(bR+I+J)/(bRJ),  τ=1/(bR+I+J),  σ=τJ,  α=τbR

for the four transfer parameters before taking limits. Use the same
symbols for their limits. All four are nonnegative, 4τ≤ℓ, σ+α≤1 and
ℓσα=τ. The [equations](lean/NetSlowCoreAbundantRows.lean) are

    s(a+h) = Bz−Aa
    st = Cz−(D+F)t
    s(y+h+H) = Ft−Oh
    s(ℓ(H−σc)) = ℓFt−H
    s(τc) = αH−c.

In particular ℓ=0 forces H=c=0. At τ=0 and ℓ>0 the last row
gives c=αH, so σc=0 and sH=Ft−H/ℓ.

## Passage to the limit

At finite rates the last two right sides have the additional terms
−e and αe, respectively, with e the normalized deviation in
(r/R−1)p. The fourth equation follows from sH=Ft−Jc and the exact
filter of [413](413_abundant_reduction.md). Thus no derivative of a
potentially unbounded flux is needed. See the [finite equations](lean/NetSlowCoreAbundantNormalized.lean).

Extract the [coefficient limit](lean/NetSlowCoreAbundantRates.lean)
on a finer filter. The [velocity bound](415_projection.md) gives
joint convergence of normalized coordinates as both index and time
vary. The [error](lean/NetSlowCoreAbundantResidual.lean) goes to zero
uniformly in time. The continuous polynomial right sides then converge
locally uniformly. The [derivative limit theorem](lean/NetSlowCoreAbundantPass.lean)
applies to the five linear readings even at zero limiting transfer
times. This gives five classical derivatives, without requiring
differentiability of the separate free binding partners in the limit.

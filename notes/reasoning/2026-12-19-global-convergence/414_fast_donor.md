# Small phosphorylated donor pool under fast transfer

Let Δ denote displacement from the positive equilibrium on a compact
invariant core. Bound |ΔZ| and |Δ(y+h)| by M, where Z=a+z+t+h.
Suppose r and r* are at least δR for 0<δ≤1 at the point in question
and at equilibrium. Use ℓ from [413](413_abundant_reduction.md) and
G=(F+O)(1+2C/(D+F+m))+2m. For all rates and all m≥0,

    δ(p*+c*) ≤ ℓ F E,
    δ²(|Δp|+|Δc|) ≤ ℓ(δG+2F E/R) M.

These [steady](lean/NetSlowCoreAbundantReserve.lean) and
[deviation](lean/NetSlowCoreAbundantDonor.lean) estimates apply at
comparable totals too. In the high-abundance case [413](413_abundant_reduction.md)
provides δ=1/2 uniformly on failure, after adjoining equilibrium.
In particular the normalized donor displacement vanishes as ℓ goes
to zero with bounded G, F, E/R and fixed δ.

## Derivation

[403](403_transfer_deviation.md) bounds both |ΔL| and J|Δc| by GM
for L=bpr−Ic, and gives |Δr|≤2M. With e=(r/R−1)p the
[identity](lean/NetSlowCoreAbundantFast.lean)
bR(Δp+Δe)=ΔL+IΔc gives |Δp|+|Δc|≤ℓGM+|Δe|.
Now |Δe|≤(1−δ)|Δp|+(p*/R)|Δr|. At equilibrium the same argument
relative to zero uses 0≤Jc*≤L*≤FE and |e*|≤(1−δ)p*.
Substitution gives the estimates.

Writing H=p+c, the [exact balances](lean/NetSlowCoreAbundantBypass.lean)

    (z+H)' = Aa+(D+F)t−(B+C+m)z+m(E−H),
    (y+h+H)' = Ft−Oh−m(y+h+H)

eliminate delivery. Thus one can investigate the instantaneous
transfer limit of these variables without estimating derivatives of
Jc. This is a step toward [127](127_finite_abundance.md), and does
not exclude nonconstant limiting trajectories.

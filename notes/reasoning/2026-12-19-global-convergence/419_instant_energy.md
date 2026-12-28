# An energy proof for strong binding and rapid transfer in regulator excess

[rapid_abundant_global](lean/NetSlowCoreAbundantRapidGlobal.lean).
Fix P≥1 bounding A,B,C,D,F,N,O, the reciprocals of A,B,C,F,O
and the ratios A/B,B/A,C/D,D/C. There is a common positive H such
that whenever

    R/E ≥ H,    KE > H,    J > H,    bRJ/(I+J) > H,

the positive equilibrium is globally asymptotically stable for every
growth rate. K denotes the removal association rate. The inequalities
imply R>Y. Use all nonnegative starts at positive growth and prescribed
totals excluding the absorbing corner at zero growth. Attraction is
uniform on compact sets of admissible initial conditions for fixed
parameters. In particular rapid reversible capture needs sufficient
productive transfer, measured here using the fraction J/(I+J).
The theorem imposes no fixed branching fraction or ordering between
the catalytic and nucleotide rates. The cutoff is existential.

## Instantaneous transfer

By the large-dilution criterion, along failures m≤P+4P². Widen
the window accordingly. If the conclusion failed for arbitrarily
large H, use [417](417_pooled_limit.md) and [418](418_moving.md),
choosing failures with ℓ=1/J+(I+J)/(bRJ) tending to zero.
At ℓ=0 the two transfer states vanish identically. For limiting
normalized deviations set

    d=a−y,   a=φ(d),   g=(D+F)/B,   r=C/(D+F),   f=F/B,   o=O/B,
    Z=Bz/A,   T=Bt/(Ar),   b₀=Z−T,   X=Z+rT,   w=a−Z.

The [reduced rows](lean/NetSlowCoreAbundantReductionZero.lean) give
with s=∂+m

    sZ=B(w−rg b₀),    sT=Bg b₀,    sd=−A(w+rfT+oX)−Oa.

These three coordinates are differentiable even when φ is only
Lipschitz. The following certificate works for every nondecreasing
1-Lipschitz graph through zero.

## Dissipation

Define the [quadratic form](lean/NetSlowCoreAbundantStorage.lean)

    S = g(Z²+rT²)+2g²r b₀²+2grf b₀T+rf(1+rg+g)T²+o(gX²+rT²),
    D = (w−rg b₀)²+rg(1+rg+2g−f)b₀²+rfT²+o(Z²+rT²).

Both are nonnegative since f≤g. In S the three middle terms equal
r(g b₀+fT)²+rg² b₀²+rf(1+rg+g−f)T². The [energy](lean/NetSlowCoreAbundantEnergy.lean)
and its derivative are

    V = A S + 2gB ∫₀ᵈ φ(u) du,
    V' = −2gB(A D + Oa² + m a d) − 2mA S.

The primitive lies between zero and ad by monotonicity. Vanishing
dissipation forces a=Z=T=0 and V=0. On a complete path in a compact
set, a positive V at any time would imply at least that energy over
the entire past. The [minimum dissipation](lean/NetSlowCoreAbundantDescent.lean)
on that compact level set is positive, contradicting bounded energy.
Thus a=Z=T=0 everywhere. Then h=0 by conservation and y'=−my.
For positive m boundedness on the whole line forces y=0. At m=0 use
[418](418_moving.md) to deduce the same. This contradicts unit
displacement, so [ℓ cannot vanish](lean/NetSlowCoreAbundantInstant.lean).
The [uniform lower bound](lean/NetSlowCoreAbundantLagFloor.lean)
on ℓ along any remaining failures at large R/E and KE proves the claim.

This closes the instantaneous-transfer, diverging-removal-association
part of [127](127_finite_abundance.md) with a direct energy argument.
Positive limiting transfer times and bounded KE remain separate.

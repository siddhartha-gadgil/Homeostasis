# A single sampling schedule for five individual species

[Five.limit and Five.uniform_readings](lean/NetSlowCoreBoundaryFive.lean)
prove the individual convergence criterion and uniform late comparison
of [449](449_transfer.md) for each of free EnvZ, ATP-bound EnvZ, the
transfer complex, free OmpR-P and the removal complex. The schedule
and margin are common to all five on a compact physical parameter
range. Measurements only need to resolve one chosen species throughout
each comparison. The result covers upstream nucleotide states as well
as the downstream output. It assumes no actual assay performance.
The cases of ADP-bound EnvZ, EnvZ-P and unphosphorylated OmpR in
[34](34_any_species.md) are still outside this Lean theorem.

## Polynomial proof for the two nucleotide states

If either z or t is constant on a minimal failure set, both are
constant by the t equation at extrema. Write X=Ft/J, g=J/A,
B=J+m, L=I+J+m, Z=B−Og, T=OJ and set

    q=(p+c)/J, d=q'=X−c−mq, v=r+c+(Og−J)q.

Then p=Bq−X+d, r=v+Zq−X+d and the [balances](lean/NetSlowCoreBoundaryDonorRates.lean)
give

    d'=L(X−mq)−(L+m)d−bpr,  v'=T(w−q),  w=a₀−mv/T.

Indeed a+gc is constant by the z balance, hence h=const+gc−Jq
and Ta₀=O(h−gc+Jq)+mR+(Og−J)X. At minimum q one has
Bq−X=p≥0. At maximum v one has w=q. Thus both Bq−X and Bw−X
are nonnegative throughout the set, including at zero growth.

Take Q'(q)=Bq−X. With the integrals denoting polynomial primitives,
define

    H=d²/2 + L(mq²/2−Xq) +
      b(∫(Bq−X)(Zq−X)dq + vQ(q) − ∫Q(a₀−mv/T)dv).

[Direct differentiation](lean/NetSlowCoreBoundaryDonorEnergy.lean) gives

    H'=−(L+m+b(Bq−X+r))d² + bT(w−q)(Q(q)−Q(w)) ≤ −Ld².

[Recurrence](lean/NetSlowCoreBoundaryDonorFlat.lean) forces d=0
and q constant, hence c constant. This contradicts [449](449_transfer.md).

# 206. A comparison independent of ADP capture and transfer kinetics

## Theorem

As in [205](205_cycle.md) take positive rates, m≥0, E>0, a positive
equilibrium at the prescribed totals, R≥35E and f=(y*+h*)/R in [1/5,3/10].
Set q=CF/(D+F) and K=N+O. Assume

    q(1+kR/K) ≤ A,     q ≤ N+2K.

Then global asymptotic stability and uniform attraction on compact
sets hold on the admissible domain of [200](200_slow_growth.md).
Neither ADP capture B, transfer association b, complex dissociation I,
phosphate delivery J nor dilution m occurs in the kinetic comparisons.
Those rates still influence the equilibrium fraction. The first
inequality requires ADP release to dominate productive ATP capture
even after allowing for binding of free OmpR-P up to the whole pool.
These are sufficient conditions without a claim of joint experimental
calibration. See [no_transfer_data](../../../LeanTheory/Design/EnvZStockCycle.lean).

More generally set Q=K+m. It suffices that

    q ≤ B+m+A Q/(Q+kR),      m(fR+E)/E ≤ N  or  q ≤ N+2K,

with the first inequality required in either case (effective).

## Proof

If α=q/B≤2 apply [204](204_allocation.md), since ν≤q. Otherwise use
the stock fraction σ=B/(B+m+A Q/(Q+kR)) of [197](197_stock.md).
The comparison gives σα≤1 so σ≤1/2. On each compact core and at the
equilibrium a+h≤σE. Hence α(a*+h*)≤E≤y* and occupied_potential gives
a potential. Write T=1/ν, w=1+l.p−λ/J, e=max(0,(λ−N)/K). By
[205](205_cycle.md), λT+w+l.a/α=1. In particular λT≤1.

More generally the proof only needs σ≤1/2, σα≤1 and either the
load bound or σq≤K+σN. The latter follows from q≤N+2K. The load
bound gives e=0. In the other case qT≥1, so
σλ≤(K+σN)λT≤KλT+σN. Thus σe≤λT in both cases.
Take z=2σ(l.a+e). We get z+2w≤2, the transfer share comparison
of [204](204_allocation.md). On every compact core −E≤L≤zE/2.
The centered estimate of [198](198_occupancy.md) gives width (1+z)E,
which also suffices for the pointwise bound. Since h*≤E/2,
the correction D of [203](203_share.md) vanishes. Apply its same
numerical certificates via centered_global in EnvZShareGlobal.
See restricted_stock and base_time in EnvZStockCycle.

## Strict extension

Take E=1, R=35, m=1/1000. In index order

    rates=(1,33367/360000,1214819/1080000,1,1014619/200000,
           12142/116901,1,507/100,2000001/699950,1000,1000),
    x*=(1/20,27/50,1/10,419/2000,279/10,1/10,13999/2000,1/2000).

Then f=1/5 and α>10. The rate comparison above succeeds while
the turnover, removal, stock and fastCycle tests fail. Even the
general time inequality of 205 fails for every c,G≥0. See
[low_balances and low_separation](../../../LeanTheory/Design/EnvZStockWitness.lean).
This is a synthetic separation of sufficient tests.

# 207. Equilibrium substrate suffices for the ADP stock estimate

## Theorems

Use the positive kinetics, m≥0, E>0, positive equilibrium, R≥35E
and 1/5≤f=(y*+h*)/R≤3/10 of [206](206_stock_cycle.md).
As there, q=CF/(D+F), K=N+O, Q=K+m. Each test gives global
asymptotic stability and compact-uniform attraction on the admissible
starts of [200](200_slow_growth.md).

* In the kinetic tests of 206 replace kR by kY for any Y≥y*.
  In particular q(1+k fR/K)≤A and q≤N+2K suffice. This uses
  total phosphorylation and makes no further sensor measurement.
* Alternatively suppose F≤O, t*≤z* and
  F t*(a*+h*)≤A a* z*. Here z* denotes free EnvZ.
* In particular the following orderings suffice.

      F≤O,   F≤A,   h*≤a*,   2t*≤z*.

The last test compares autophosphorylation with catalytic removal
and ADP release. It compares the removal complex with free EnvZ–ADP
and ATP-bound EnvZ with free EnvZ. It requires no absolute rate
values. These are additional hypotheses, without a claim that the
published abundance and phosphorylation measurements establish them.
See [measured_release, available, distribution and orderings](../../../LeanTheory/Design/EnvZStockAssay.lean).

## Controlling the peak

Write σ(Y)=B/(B+m+A Q/(Q+kY)). The proof of 197 gives the bound
a+h≤σ(M)E on any compact core where free OmpR-P is at most M.
We use this first at the stationary singleton with M=Y. The proof
of [206](206_stock_cycle.md) at σ=σ(Y) yields the potential and
σ(l.a+e)≤1 in its small-stock case. Only the bound on other cores
remains. Set M=max(Y,max y on the core). Then

    σ(M) ≤ (M/Y)σ(Y),     −E ≤ L ≤ (M/Y)E.

The first inequality follows by bounding the numerator and denominator
of B(Q+kM)/((B+m)(Q+kM)+A Q) separately. Apply pool_core_width
with width E+(M/Y)E and ρ=1, using the closed barrier as in 201.
Thus M≤Y+2E+(M/Y)E. Since Y≥y*≥6E this gives M≤8Y/5.
Consequently L≤2σ(Y)(l.a+e)E, exactly the bound needed in 206.
The core bound is not a bound on arbitrary initial transients.
See [sublinear, stock_peak](../../../LeanTheory/Design/EnvZStockPeak.lean),
[local_stock, local_effective and local_release](../../../LeanTheory/Design/EnvZStockCycle.lean).

## Occupations

At Y=y* complex balance gives Q/(Q+ky*)=a*/(a*+h*).
Hence the first effective test becomes

    q(a*+h*) ≤ (B+m)(a*+h*) + A a*.

ATP balance gives q z*≤(F+m)t*. If t*≤z* and
F t*(a*+h*)≤A a* z*, multiplication shows the effective test.
Also F t* = O h*+m(y*+h*+p*+c*), so m≤F since y*+h*≥7E.
Therefore q≤F+m≤2F≤2O. The simple orderings imply the required
product comparison by a*+h*≤2a* and 2t*≤z*.

## Exact example

At E=1, R=35, m=1/1000 take

    rates=(4,69/100,64761/29000,1,50747/14000,6071/103230,
           1,507/100,20001/6950,10,10),
    x*=(1/20,29/100,7/50,37/100,279/10,1/10,139/20,1/20).

Then f=1/5, α>5/2. Both the new comparison at Y=fR and the
ordering test apply. The previous effective comparison using R fails,
as do the turnover, removal, stock, fastCycle and residence time
tests. See [assay_balances, assay_orderings and assay_separation](../../../LeanTheory/Design/EnvZStockSample.lean).
The parameters illustrate the mathematics and are not a biological fit.

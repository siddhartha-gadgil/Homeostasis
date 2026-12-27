# A rate ordering without a transfer or occupancy test

Use [204](204_allocation.md) notation. Assume positive rates and sensor
supply E, nonnegative growth m and a positive equilibrium with prescribed
totals, R ≥ 35E and 1/5 ≤ f = (y+h)/R ≤ 3/10. Here y is free OmpR-P
and h is the removal complex. Write K=N+O for its chemical exit rate
and α=CF/[B(D+F)] for productive ATP capture relative to ADP binding.

**Theorem.** Global asymptotic stability, with uniform attraction on
compact sets of admissible starts, holds if
$$
                   α≤1,\qquad A≤O+2N .
$$
One may replace the second comparison by
$$
              AK≤(O+2N)(K+k(fR-E)).
$$
See [simple and ordering](lean/ResidenceOrdering.lean).
The first comparison holds, for example, if ATP capture is no faster
than ADP binding. The simple test compares ADP release with chemical
exits from the removal complex. No separate transfer or removal
association measurements are required in the simple test. The
abundance and pooled phosphorylation comparisons are motivated by
separate experiments. The kinetic orderings remain assumptions.
The hypotheses apply at a given equilibrium. At zero growth the
usual stationary boundary exception and fixed totals apply.

## General inequality

Let T=(C+D+F)/(CF)+1/J, W₀=(J+I)/(Jb(1−f)R),
S₀=(K+k(fR−E))/(AK) and β=1/α. [combined](lean/ResidenceRates.lean)
requires only α≤2 and
$$
             1≤(2K+N)T+NW₀+((2K+N)β-K)S₀.
$$
This includes the turnover ceiling of 204. For α≤1 the coefficient
of S₀ is at least K+N, proving the stated ordering.

In [205](205_cycle.md) write W for the actual waiting time,
S=(K+ky)/(AK), P=kyO/(AK), a₀ for the ADP coefficient of the potential
and λ for its rate. Then
$$
  λ(T+W)+βa₀=1,\qquad a₀=P+λS.
$$
Use W≥W₀, S≥S₀. The coefficient c=(2K+N)β−K is nonnegative.
Multiplying the test by λ and substituting the first identity gives
$$
 λ-N ≤ 2KλT+K(2β-1)a₀-cP.
$$
Thus e=max(0,(λ−N)/K) satisfies a₀+e+2λW≤2. This is the
[scalar step](lean/ResidenceCredit.lean). The earlier transfer
share and centered gain theorems now apply. Retaining the positive
ADP residence term permits arbitrarily small T.

## Exact examples

In [example_order](lean/ResidenceExample.lean), m=E=1, R=35,
f=9/35, α<1 and A=21=K. The removal complex holds 25% of EnvZ.
Both load and turnover alternatives in 204 fail, as does 16h≤a
from [274](274_free_contrast.md).

In the [second family](lean/ResidenceFamily.lean), keep those totals,
growth and f and use arbitrary 0<u<0.01. In species and rate order take
$$
 x=(u,.01-u,.01,.01,25.99,.01,8.04,.96),
$$
$$
 (10/u,(10.96+u)/(.01-u),10/(.01-u),1,998,998/25.99,
 1,996,6.72/(8.04u),5,1).
$$
The relaxed ordering applies. Both alternatives in 204 and the simple
release comparison fail throughout, while h/a=.96/u is
[unbounded](lean/ResidenceExample.lean). These are model constructions.

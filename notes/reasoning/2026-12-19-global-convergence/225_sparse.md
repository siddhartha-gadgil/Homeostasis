# 225. Slow exit at low conditional occupancy

Take the positive rates, m≥0, E>0 and positive equilibrium with prescribed
totals of [209](209_complex.md). Assume R≥35E and 0.24R≤y+h≤0.30R.
Set D₀=a+h+z, θ=h/D₀≤1/2, γ=min(1/2,(a+h)/D₀).
With α=CF/(B(D+F)) and K=N+O it suffices that

    γα ≤ 1,      θ m (1+y/E) ≤ θ N + K/5.

Then global asymptotic stability and compact-uniform attraction hold
on admissible starts, with the closed boundary exception as before.
Equivalently multiply the second comparison by 2E as in
[sparse_global](../../../LeanTheory/Design/EnvZSparseRemoval.lean).
The conditional occupancy is among ADP-bound and free sensor states.
It determines how much weight to give a slow chemical exit. These
additional sensor and rate comparisons require independent evidence.
The two protein scales come from separate experiments.

## Argument

Use the previous potential, which exists since α(a+h)≤2E≤y.
The equilibrium identity λE=m(y−L(x))≤m(y+E) gives
2θ max(0,(λ−N)/K)≤0.4. Write e for this maximum.
As in [222](222_scaled.md), l.a≤α(1−w) where w is the waiting
share. Thus b=2(γ l.a+θe)≤2(1−w)+0.4, giving b≤2.4 and
transfer fraction ≤(2.4−b)/4 by sparse_budget.
The split peak proof of 209 works with b/2≤1.2 since
Y≤y+2E+1.2(Y/y)E still precludes Y>2y for y≥6E.
This gives L≤bE on compact cores. The split norm width from 209
is (1+b)E and h≤E/2. Apply the high phosphorylation band of 222.

## Separation

[sparse_separation](../../../LeanTheory/Design/EnvZSparseExample.lean)
checks a constructed equilibrium at m=E=1, R=35, y+h=9.45,
K=0.8, θ=0.01. It violates θν≤K+θN from 209, α≤2.4,
and even 6kR≤m. These are comparisons with specific sufficient
conditions. The example makes no claim of cellular calibration.

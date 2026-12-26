# Comparing balanced and mixed peaks without an ADP release test

Use [254](254_balanced.md) notation. Let G=z+t+p+c, X=a+h, P=y+h,
Q=N+O+m. Values without arguments denote equilibrium. Assume positive
rates and growth, R≥35E, P≤0.30R and O≥15m. Let Z be the mixed
observable of [247](247_mixed.md), L the balance of 254.

On every compact complete core, at any maximum u of Z,

    r(u) ≥ 0.83r.

At every point x of the core,

    nX(x)+G(x) ≥ 0.83na.

Assume also h≤0.04a. Then

    nG(x) ≤ 1.254(1+n)G.

If in addition P≥0.24R, then

    na(x)+1.17E ≥ 0.5665na.

In particular, 18E≤na implies a(x)≥a/2 by free_sensor_half.

These estimates allow arbitrary donor partition and arbitrarily slow
ADP release. They concern complete trajectories on the prescribed
totals. They do not bound initial transients from arbitrary starts.
The last estimate controls the sensor form that captures OmpR-P,
even though the mixed observable measures it together with the
removal complex. It becomes useful at high productive competition.
Convergence in the remaining slow-release regime is open.

## Proof

Take a maximum v of L. The balanced drift implies y(v)≤P+E since
above that threshold all three terms oppose an increase, with strict
dilution loss. Write D=L−(1−s)Z. Then D(u)≤D(v)≤y(v)+E.
Also D(u)≥y(u)−(E+0.30R)/15 by the weight bound in 255.
Thus r(u)≥R−P−3E−(E+0.30R)/15≥0.83r.

At the mixed maximum the drift gives

    0.83wG(u) ≤ n(A+m)X(u),     n(A+m)a ≤ wG.

If G(u)≥G then X(u)≥0.83a. If G(u)≤G then X(u)≥X by
conservation. Under the additional complex test G(u)≥G implies
X(u)≤1.04a, so in either case G(u)≤1.254G.
Use 0≤Z+nX≤G pointwise to pass to x. Whenever X(x)≤X(u),
n(X(u)−X(x))≤G(u)≤G(x). This proves both stock estimates.

Finally take v maximizing h and t minimizing Z. Then
r(t)≤R≤1.49r, so n(A+m)a(t)≤1.49wG(t). If G(t)≤G, use
wG≤1.04n(A+m)a. Otherwise X(t)≤X. Hence a(t)≤1.55a.
By Z(t)≤Z(v) and h(t)≤h(v), na(v)≤1.55na+E.
At the complex maximum Qh(v)≤kRa(v)≤0.17Qa(v), using the
lower bound on P and the complex test. Subtract the resulting
upper bound on nh(x) from the lower bound on nX(x).

See BalanceRow.mixed_floor, BalanceRow.cross_stock and
BalanceRow.cross_free in [EnvZDrivenCrossPeak.lean](../../../LeanTheory/Design/EnvZDrivenCrossPeak.lean).

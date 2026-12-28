# 369. A uniform slow-transfer cutoff down to vanishing sensor dosage

[Lean theorem](lean/NetSlowCoreNoFloor.lean). In the notation of
[368](368_slow_global.md), fix A,B,C,D,F,N,O and H positive. There is
a single δ > 0 such that

    kE ≤ H,    0 < J < δ

imply global asymptotic stability of the positive equilibrium. All
rates and totals are positive. At m > 0 all nonnegative starts are
allowed. At m = 0 require R > Y, the prescribed totals and exclusion
of the absorbing point p = E, y = R. Attraction is uniform on compact
sets of admissible starts at fixed parameters.

This removes the positive lower bound on kE. At fixed removal association
rate k and a fixed upper bound on EnvZ, the same catalytic cutoff now
works as sensor abundance tends to zero, even with independently varying
transfer association b, dissociation U, regulator abundance R and growth.
This includes severe sensor scarcity and long-lived transfer complexes
simultaneously. The conclusion is qualitative. Neither a uniform time
to adapt nor an experimentally calibrated threshold follows.

## Why localization is needed

Suppose stability fails as J tends to zero. By [the earlier
tests](lean/NetSlowCoreExit.lean), U+J+m tends to zero and both m and
bE are O(J). On every admissible compact invariant core,

    Z = a+z+t+h ≤ Z₀ = C₀(m+J)E,    ku ≤ H₀,    u = y+h.

Here t denotes ATP-bound sensor. If br ≥ D₀(m+J) everywhere on the
core then [the one-coordinate estimate](lean/NetSlowCoreSupply.lean)
already gives a singleton. The constants are independent of the
variable parameters. When kE can vanish, bR can stay large even
though bE is small. We show that on a nonsingleton core br must be
uniformly small. The free reactant r is what matters in the binding
term.

## Two bounds on transfer occupancy

Write l = U+J+m, d = b(R-u) = b(r+c). Then

    c' = br(E-c-Z) − l c,    d' = −b(Jc−Oh−mu).

At a maximum of u one has mu ≤ JE, so this holds throughout the core.
Choose G > 0 arbitrarily small with GC₀ ≤ 1. For small enough J,

    G Z₀ ≤ l E,  l ≤ G/16,  bE ≤ G/64,  2bO Z₀ ≤ G l.

In particular −(G/64)l ≤ d' ≤ G l. At extrema of the two products
below their [derivatives vanish](lean/NetSlowCoreBarrier.lean). This gives

    (d+G/16)(E−c) ≥ l E/2,
    (d−G)(E−Z₀−c) ≤ 2 l E.

For the [first inequality](lean/NetSlowCoreVacancy.lean), put q=G/16.
At a minimum, if the bound failed, then
−c' ≥ l E−(d+q)(E−c) > l E/2. The derivative of the product would
be positive since d' ≥ −ql/2.

For the [second inequality](lean/NetSlowCoreOrder.lean), d ≤ G
bounds the product by G Z₀. Otherwise at a positive maximum set
w=E−Z₀−c > 0. Then br ≥ d/2 and

    0 = d'w − (d−G)c' ≤ G l E + (d−G)(l E − d w/2).

Together these estimates strictly order c. At d ≤ G/16 the vacancy
E−c is at least 4l E/G, whereas at d ≥ 2G it is at most 3l E/G.

## A single core cannot span both regimes

Suppose there are states i,j with d(i) ≤ G/32 and d(j) ≥ 3G.
Take T = (u(i)+u(j))/2. With L,V,β as in [365](365_corrected_output.md)
use the [linear observable](lean/NetSlowCoreTilt.lean)

    W = u − βh − βkT L.
    W' = (1−βkTV)Jc − m(W+βkTVE) + βka(T−y).

Since kT ≤ H₀, one has 0 ≤ u−W ≤ C₁ E with C₁ fixed. Choose J so
small that b C₁ E ≤ G/32. At a maximum x and minimum z of W one has

    d(x) ≤ G/16,    d(z) ≥ 2G,
    W(x) > T+E,    u(z) < T,    y(x) > T > y(z).

Thus c(x) < c(z). The zero derivative at x forces 1−βkTV > 0,
using W(x)>0 for m>0 or a(x)>0 on the admissible closed core for m=0.
Every term in W'(x) is now at most its counterpart in W'(z), with
strict inequality in the first term. This [contradiction](lean/NetSlowCoreSplit.lean)
proves the split.

If d > G/32 everywhere then br ≥ G/64 and the one-coordinate result
applies for small J. Otherwise d < 3G everywhere. Thus, on a
[nonsingleton core](lean/NetSlowCoreDichotomy.lean), for all pairs x,z,

    b(r(x)+p(z)) ≤ 4G.

The [local limit](lean/NetSlowCoreLocal.lean) allows G arbitrarily
small. The planar projection and corrected directional estimates only
need this local bound in place of b(R+E), as verified by
[local_signs](lean/NetSlowCoreLocalSigns.lean). The topological
argument of 368 now applies without any lower bound on kE.

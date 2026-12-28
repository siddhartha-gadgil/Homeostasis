# Active EnvZ and equilibrium supply at small or zero growth

[uniform_active_pool](lean/NetSlowCoreAdjustUniform.lean) formalizes the
supply comparison in the positive active pool case of
[123](123_uniform_slow.md). It replaces the time-translation argument
for this step with a weighted maximum.

Let Q be the maximum of Z=a+z+t+h on a compact invariant core containing
the equilibrium. Use the usual positive W condition for a closed core
to exclude the absorbing state. Here write ε=mE+Jc* for the equilibrium
supply to the active sensor pool. Take P≥1 bounding

    1/A, 1/B, 1/C, A/B, B/A, C/D, D/C, F, 1/F, 1/O, Y/Q

where Y is the undiluted free OmpR-P set point. The final condition is
written Y≤PQ. In the normalized units of 123, Y=ACF/(B(D+F)), so it
is bounded under these rate assumptions. Neither N nor the individual
exchange speeds need an upper bound. Put

    T = P+(1+P)P+(1+P(1+P))P,    L = P+2+P³,
    H = 16LT⁵,                    V = 1+2(1+(P+1)P)P.

For 0≤m≤1, mVP≤1 and Hη(1+L)≤1/2, the theorem gives

    Q ≤ 2Hε,    ε ≤ (1+P)Q,    Q ≤ 4HV a*,    Z+y ≤ (1+L)Q.

Thus the active sensor maximum, equilibrium supply and ADP-bound
equilibrium concentration control each other, since a*≤Q. This prevents
a degeneration of the reference concentration in the removal reaction
when normalizing deviations. The constants are sufficient estimates
for the limiting argument, with no physiological calibration.

## Proof

Use d=1/A, g=(1+Bd)/C, b=(1+Dg)/F (here b denotes a weight),
f=b/(2L), c₀=min(1,Of). The earlier output bound gives y≤LQ
by [window_output](lean/NetSlowCoreAdjustWindow.lean). Maximize

    X = (b+g+d)a+(b+g)z+bt+(b+g+d+f)h+fy.

At the maximum, the two binding terms cancel and

    0 = (b+g)mE+(b+g+f)Jc−(a+z+t)−Ofh−mX.

There X≥bQ and X≤(b+g+d+f)Z+fLQ. Consequently
bQ/2≤(b+g+d+f)Z, while c₀Z≤(b+g+f)(mE+max Jc).
See [adjustable_load](lean/NetSlowCoreAdjustLoad.lean).
The transfer peak bound gives max Jc≤Jc*+η(Z*+y*).
Combining these inequalities gives

    Q ≤ 2(b+g+d+f)(b+g+f)/(c₀b) · (ε+η(1+L)Q).

[uniform_pool_cost](lean/NetSlowCoreAdjustCost.lean) bounds the
prefactor by H using b+g+d≤T, bT≥1 and OT≥1. Absorb the last
term to obtain the first claim. The equilibrium identity
ε=mZ*+Ft* gives the second. For the third use

    q=m+(F+m)C/(D+F+m),
    ε=(m+q(A+m)/B)a*+(m+qm/B)h*,    (m+O)h*≤ε.

The first coefficient is at most V and m+2qm/B≤mV≤O. Hence the
last contribution is at most ε/2, giving ε≤2Va*. See
[reserve_bound](lean/NetSlowCoreAdjustReserve.lean) and
[positive_pool](lean/NetSlowCoreAdjustPool.lean).

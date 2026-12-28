# Supply and removal by direct peak comparisons

[supply_global](lean/NetSlowCoreAxisSupplyGlobal.lean) proves the two
inequalities of [171](171_supply.md) by elementary peak comparisons.
For positive rates, totals and dilution m, write

    q₀=CF/(D+F+C+m),   q=CF/(D+F+m),   s=(O+q₀)/m.

If s≤1 and 2qs≤m+O then the positive equilibrium is globally
asymptotically stable from every nonnegative start. This applies for
arbitrary association, dissociation, transfer catalysis, ADP exchange
and dosage. Slow acquisition through the ATP branch can meet this
test even when transfer is fast. It makes no claim that cellular
growth typically exceeds removal.

The same file gives a separate test, supply_test. With y* the
equilibrium free OmpR-P, it suffices that

    2Bs K y* + (A+m)K E max(s−1,0) < (A+m)(N+O+m)+m K y*.

This allows s>1 and needs no exchange window. The [supply estimate](lean/NetSlowCoreAxisRelayDose.lean)
m y*≤FE is available if y* is unknown and 2Bs≥m.

## Two direct estimates

Use deviations on a compact invariant core. Let H and U denote the
absolute maxima of Δh and Δ(y+h), respectively. We first prove

    mU ≤ (O+q₀)H.

Assume the reverse strict inequality. For the [three coordinates of
398](398_relay.md) let t,z,a denote their absolute maxima, respectively.
At their [peaks](lean/NetSlowCoreAxisRelayPeak.lean), keeping dilution
in each row gives, with ℓ=CF/(D+F),

    (D+F)(t−z)+mt ≤ OH,
    ℓ(z−U)+mz ≤ B(a−z)+CD/(D+F)(t−z)+OH,
    A(a−z)+ma ≤ (O+Aℓ/B)H.

If t>U then (D+F)(z−t)≥q₀H, hence z≥t. Whether a≤z or a>z,
the last row gives B(a−z)≤ℓH. The middle row now implies

    (C+m)(z−t)+q₀H < ℓH,

contradicting (D+F+C+m)q₀=(D+F)ℓ. Thus
[t≤U](lean/NetSlowCoreAxisSupplyGain.lean). In the loop estimate
of 398 the term brL disappears, which
[contradicts](lean/NetSlowCoreAxisSupplyOutput.lean) mU>OH.

Put V=sH. Use X,Y,Z for absolute maxima of the deviations of
a+h, a+h+z−(y+h) and the mobile sensor pool minus (y+h).
The [cumulative peaks](lean/NetSlowCoreAxisPeaks.lean) give

    (A+m)X ≤ AH+B(Y−X+V),
    C(Y−X−V)+mY ≤ D(Z−Y)+OH,
    F(Z−Y)+mZ ≤ OH.

If Y>X+V, then mY≥mV≥OH. The last row forces Z≤Y and the
middle row gives a contradiction. This proves the second
[estimate](lean/NetSlowCoreAxisSupplySensor.lean)

    (A+m)X ≤ AH+2BV.

At a [peak of the removal complex](lean/NetSlowCoreAxisSupplyPeak.lean)
expand Δ(ay)=aΔy+y*Δa. With L=N+O+m,

    (L+K y*)H ≤ K E max(s−1,0)H + K y* X.

Thus the strict test forces H=0. The output bound then gives U=0,
and [the other coordinates vanish](lean/NetSlowCoreAxisSupplyCore.lean).

For the rate-only criterion, [equilibrium balances](lean/NetSlowCoreAxisSupplyBalance.lean)
give (m+O)h*<Ft*=qz*, Bz*=(A+m)a*+mh* and K y* a*=Lh*.
Consequently 2s h*<z* and 2Bs K y*<(A+m)L+m K y*. This proves
the strict test even at equality in both rate conditions.

## Explicit bounds at low growth

Using y*≤min(R,FE/m) and max(s−1,0)≤s gives the
[dosage criterion](lean/NetSlowCoreAxisSupplyDose.lean)

    K(E+2(B/A) min(R,FE/m))(O+q₀) ≤ m(N+O+m).

The unused positive term m K y* ensures strictness even at equality.
As q₀≤F, a [simpler sufficient condition](lean/NetSlowCoreAxisSupplyLinear.lean)
is

    K(E+2(B/A)R)(O+F) ≤ m(N+O).

Thus under proportional reduction of both totals, the range of
possible failure shrinks at least linearly in the dosage scale. This
needs no bound on ATP exchange, absolute ADP exchange speed or transfer
kinetics. It does not control the limit of low EnvZ at fixed OmpR
as sharply as the first criterion. Neither criterion covers zero growth.

The [simple growth bound](lean/NetSlowCoreAxisSupplySimple.lean)
m≥O+√2 CF/(D+F) from 171 follows by squaring m−O and using
q₀≤q≤CF/(D+F).

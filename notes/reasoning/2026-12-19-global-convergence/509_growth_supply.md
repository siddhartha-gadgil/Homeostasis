# 509. Growth relative to supply suffices at arbitrary binding and transfer rates

[Theorem growth_supply](lean/NetSlowCoreBoundaryWindowLowInputGrowthSupply.lean).
For positive rates, totals and dilution m, set Qₘ = CF/(D+F+m).
The positive equilibrium is globally asymptotically stable if

    5 Qₘ (A+B+m)(N+O+m) ≤ m B (O+m).

All nonnegative starts qualify. Attraction is uniform on compact sets
at fixed parameters. The inequality is independent of b,I,J,K,E,R.
It requires no order between the undiluted set point and the regulator
total. In particular the uncertain binding rates and sensor dosage need
not be measured to apply this sufficient test in the model.

[Corollary growth_floor](lean/NetSlowCoreBoundaryWindowLowInputGrowthFloor.lean).
For Q = CF/(D+F), assume

    10 Q (N+O) ≤ BO.

Then it suffices that

    m ≥ 10 Q (1+A/B)(1+N/O).

At fixed A,B,N,O, this leaves a possible failure only in a growth
window of order Q as supply falls to zero. In contrast with a test
requiring m > O, this can apply even for growth slow compared with
phosphate removal. This is a sufficient bound, not an estimate of an
observed transition. The results do not cover m = 0.

## Proof

Write H = D+F+m. The [weights](lean/NetSlowCoreBoundaryWindowLowInputGrowthWeights.lean)
for the six coordinates of the [comparison](lean/NetSlowCoreBoundaryWindowCompare.lean)
are (1,1,1,1,x,t), with x,t positive and

    (A+m)x ≤ 2(A+m+B),    Ht ≤ 3C,
    B(1−x+t)+(A+m)(2−x) ≤ 0,    C(1+x−t) < Ht.

One choice uses a = B/(A+m), c = C/H. For a ≤ c take
x = 2+2a and t = min(3c,3+2a). Otherwise take x = 2+2c
and t = min(3c,1+2c). Thus Ft ≤ 3Qₘ even at high ATP occupancy.
The two last rows point strictly inward since row five also has
the term −2m. Equal first four weights cancel all positive transfer
couplings in their comparison. Split the removal product difference
as a_free Δy + y* Δa_free. It remains to show K y* x + Ft < m.

At equilibrium (O+m)h* ≤ Qₘ z*, Bz* = (A+m)a* + mh* and
K a* y* = (N+O+m)h*. Consequently for L = B(O+m)−mQₘ,

    L K y* ≤ Qₘ (A+m)(N+O+m).

This [gain bound](lean/NetSlowCoreBoundaryWindowLowInputGrowthGain.lean)
gives the [sharper test](lean/NetSlowCoreBoundaryWindowLowInputGrowthTest.lean)

    L > 0,    2 Qₘ (A+B+m)(N+O+m) < (m−3Qₘ)L.

The stated factor five follows using
m² + B(O+m) ≤ (A+B+m)(N+O+m).

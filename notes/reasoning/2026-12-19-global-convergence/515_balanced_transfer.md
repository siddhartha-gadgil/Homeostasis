# 515. Supply up to the reverse exchange rate

[Theorem balanced_transfer_global](lean/NetSlowCoreBoundaryWindowLowInputBalancedTransfer.lean).
Use the notation and domains of 514. The three sufficient conditions for
global asymptotic stability at every dilution become

    Q ≤ B,    OP ≥ 1000,    1000 T η ≤ 1.

The first allows the effective phosphorylation rate to reach the
reverse exchange rate. Previously a factor of nine separated them.
No claim of sharpness or experimental calibration is intended.

At m=0 apply 511. For 0<m≤8η the signed argument of 514 already
uses only Q≤B for slow catalysis. In the effective binding case,
apply the intermediate growth argument of 513 directly with H=1.

At m≥8η use the first test of 510. Write S=m+(F+m)C/(D+F+m).
Since 1/Q, 1/F and 1/O are at most T, we have
1000η≤min(Q,F,O). Hence the [supply estimate](lean/NetSlowCoreBoundaryWindowLowInputSupplyTime.lean)

    ηS ≤ η(m+Q+mQ/F) ≤ ηQ+mQ/500 ≤ mQ.

Even Q≤50B suffices in this last growth range. Bound 8AηS by
8mAQ≤8mBO/1000 using OP≥1000. Bound 9mηS by
9mηQ+9m²Q/500. With 1000η≤O these bounds give the
[required comparison](lean/NetSlowCoreBoundaryWindowLowInputSupplyHigh.lean)

    η[9mB+S(8A+9m)] ≤ mB(O+m).

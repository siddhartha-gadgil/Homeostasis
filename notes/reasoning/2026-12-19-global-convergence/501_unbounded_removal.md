# 501. Uniform stability for arbitrarily fast removal binding

**Theorem** ([supply_cutoff](lean/NetSlowCoreBoundaryWindowLowInputUnified.lean)).
Fix E,R > 0, a ceiling Ymax < R, and the seven positive rates
A,B,b,I,J,N,O. There is q > 0 such that all positive C,D,F,K with

    Q = CF/(D+F) ≤ q,    Y = AQ(N+O)/(BKO) ≤ Ymax

give global asymptotic stability at every dilution m ≥ 0. The same
initial conditions as in 500 apply. In particular, the upper bound
on the removal association rate K in 500 is unnecessary.

**Corollary** ([prescribed_positive](lean/NetSlowCoreBoundaryWindowLowInputUnified.lean)).
One q works for every desired undiluted output 0 < y ≤ Ymax,
by choosing K = AQ(N+O)/(BOy). There is no positive lower cutoff
on y. Increasing removal binding can drive the set point arbitrarily
low in this model without invalidating the stability guarantee.
This says nothing about the limiting system at infinite binding,
the time to equilibrate, or whether cells realize such rates.

## Proof

The key is to avoid estimating the removal feedback by a constant
proportional to K. Choose η small enough that

    4000η(N+3O) ≤ min(N,O).

At m ≤ 2O the [balance coefficient](lean/NetSlowCoreBoundaryWindowLowInputRow.lean)
of the removal complex satisfies 1000η ≤ δ ≤ 1−1000η.
At positive growth the lower bound follows by evaluating the exact
linear balance on the state with all sensor in the removal complex.
This is an algebraic evaluation, independent of whether that state
is in the compatibility class. At zero growth δ = O/(N+O).

Write H for the maximum absolute deviation of the removal complex
and M for the maximum over all species. Both δ and 1−δ give a
strict saving in the [weighted estimate](lean/NetSlowCoreBoundaryWindowLowInputWeight.lean).
At a peak of the absolute deviation of r−p this yields

    |r−r*| ≤ (1−1000η)H + 18ηM.

For m > 2O use the derivative of r−p directly at that peak,
obtaining a coefficient 1/2 on H. If H > M/20, the free regulator
bound and the transfer complex estimate imply
|(r−r*)+(c−c*)| ≤ H. In the [removal equation](lean/NetSlowCoreBoundaryWindowLowInputFree.lean)
the term K a H then cancels, leaving a contradiction from the
positive dissociation and catalytic rates. This removes K from
the scale selection in both cases of 500.

# 485. Seven sensor totals without the stronger ADP condition

**Theorem** ([relative](lean/NetSlowCoreBoundaryWindowMobileGlobal.lean)).
Take positive rates and totals satisfying

    B ≥ 20 max(A,F),   D+F ≥ 2C,   min(J,O) ≥ 20F,
    R ≥ Y + 7E.

For every dilution m ≥ 0 the positive steady state is globally
asymptotically stable with uniform attraction on compact subsets of
admissible starts. All nonnegative starts qualify at m > 0.
At zero dilution prescribe the totals and exclude the absorbing corner.
This combines the weaker capture condition and smaller regulator
reserve of 484. There is no direct inequality on b,I,K,N. As before
Y must be evaluated at the actual rates. A sevenfold excess over the
threshold in units of sensor total is a sufficient condition only.

## Retaining the common donor contribution

Keep the split and the fast weights of 483. At slow transfer lower
the G and U weights to 70 and 70+3ρ. The donor pool estimate in 484
still gives |V−X| = |Δc| < 2.9M. This comparison is independent of
which coordinate attains its maximum. For m ≥ q/5 the two direct
regulator tests are strict since 70m exceeds 5.65q+3(q+m).

At lower dilution let P = (a−b')X + b'V + γT − nZ be the signed
correction in the balanced observable, with 0 ≤ b' ≤ a ≤ 1,
0 ≤ γ ≤ 1 and 0 ≤ n ≤ 1/20. Apply the [three peak comparisons](lean/NetSlowCoreBoundaryWindowMobileActive.lean)
with any L ≥ max(3M,V+3M,X+19M). At the selected peak the
signed G+lH is at most L. The new feature is that L can be
chosen after selecting the peak.

In the slow case take L=P+(59−24a)M. The last two terms of P
cost at most 7.5M. The first two have absolute value at most 24aM
and differ from aV or aX by at most 3aM. Thus L satisfies the three
lower bounds and L ≤ 66.5M. See [shift_budget](lean/NetSlowCoreBoundaryWindowMobileBox.lean).
Consequently the maximum penalized score is at most (59−24a)M.
Restoring P at any other point costs at most (24a+7.5)M and the
penalty at most 2.28M. This gives [|G|,|U| ≤ 69M](lean/NetSlowCoreBoundaryWindowMobileControl.lean).
In the fast case take L=P+74M and use |P| ≤ 32M as before.

The removal equation now gives |H| ≤ 91M on the slow side.
Hence |Δa| ≤ 126M for ADP-bound EnvZ, |Δz| < 9.2M and
|T| < 4.65M. The correction to the donor pair costs at most 5.7M.
If V+Q' is active then V ≥ 9.5M and the signed free regulator
deviation is at most 61M. The [sign argument](lean/NetSlowCoreBoundaryWindowMobileSlow.lean)
closes since 6.5(9.5)>61.

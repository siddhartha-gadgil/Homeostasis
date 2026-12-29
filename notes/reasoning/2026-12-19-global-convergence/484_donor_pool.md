# 484. A weighted donor pool reduces the sufficient reserve

**Theorem** ([relative and compact_reserve](lean/NetSlowCoreBoundaryWindowMobileGlobal.lean)).
For positive rates and totals assume

    D+F ≥ 2C,   min(J,O) ≥ 20F.

Either of the following pairs of inequalities suffices:

    B ≥ 20 max(A,F)   and   R ≥ Y + 14E,
    B ≥ 60 max(A,F)   and   R ≥ Y +  7E.

For every dilution m ≥ 0 the positive steady state is globally
asymptotically stable with uniform attraction on compact subsets of
admissible starts. All nonnegative starts qualify for m > 0.
At m = 0 prescribe the totals and exclude the absorbing corner.

The second criterion trades faster ADP capture for a smaller excess
of response regulator over the output threshold. The numbers are
sufficient bounds from a global argument. They are not estimates of
the minimum protein ratio or evidence of an in vivo transition.

## Absolute donor supply

Set q=F. Write p,c,r,t for phosphorylated sensor, transfer complex,
free unphosphorylated regulator and ATP-bound sensor. On a compact
invariant core, the existing stock bound gives r ≥ 4.5E. At a
maximum of t, 2t ≤ z where z is free sensor, so t ≤ E/3 everywhere.
Set s=4.5bE. At a maximum of

    (I+s+J)p + (I+s)c

the derivative is at most (I+s+J)Ft − Js(p+c).
The sum p+c there bounds p everywhere. Consequently

    13.5 bp ≤ q + Iq/J + g/20,    g=br*.

Here r* ≥ 6.5E by [spare](lean/NetSlowCoreBoundaryWindowMobilePeak.lean).
Indeed at equilibrium c,h ≤ t/20. If y* ≤ Y use regulator conservation.
Otherwise the critical drift forces W ≥ E+R, and W ≤ E+r*+E/40+h.
This proves r* ≥ R−Y−E/2 in either case.

Use the new [flux estimate](lean/NetSlowCoreBoundaryWindowMobilePeak.lean)
in both branches of 483. On the slow side
1.95(23.9)+134(1+1.95/20)/13.5 < 57.995. On the fast side
1.95(12.68)−97.32(1+1.95/20)/13.5 > 16.4.

## Only one corrected row needs a transfer sign

In the [slow proof](lean/NetSlowCoreBoundaryWindowMobileSlow.lean)
the transfer term occurs only when V+Q' itself is maximal. In that
case the signed V is at least 21M minus twice the maximum correction.
The ordinary bound |Q'| ≤ 6.7M implies V ≥ 7.6M and the signed
free regulator deviation is at most 102.4M. Use 13.5(7.6) > 102.4
and r* ≥ 13.5E under the first hypothesis.

Under the second hypothesis [free sensor and ATP](lean/NetSlowCoreBoundaryWindowMobileFree.lean)
deviations are below 3.8M and 1.9M. Thus |Q'| ≤ 2.95M,
V ≥ 15M and the signed free regulator deviation is at most 95M.
Now 6.5(15) > 95 suffices. The sign of Z follows as in 483.

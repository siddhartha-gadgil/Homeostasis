# 221. A sharper competition and residence test at 35-fold abundance

Keep the hypotheses on kinetics, growth, equilibrium and admissible
starts of [203](203_share.md), with R≥35E and 1/5≤f=(y*+h*)/R≤3/10.
Write K=N+O, d=m(fR+E)/E, α=CF/[B(D+F)].

**Theorem.** Suppose G≥α and L≥0 satisfy

    d ≤ N + L K,     (2+L−G)² ≤ 8G(2−G−L).

Then global asymptotic stability and compact-uniform attraction hold.
In particular for fR≤10.5E it suffices that

    α ≤ 8/5,    K ≥ 35m.

Take G=8/5, L=1/3. The pool cap holds automatically at R=35E.
See fraction_global and fraction_pair in
[EnvZShareFraction](../../../LeanTheory/Design/EnvZShareFraction.lean).

## Observations

With the two trace assumptions and cross-condition comparisons of
[220](220_windows.md) at positive growth, it now suffices to reach an
ADP-bound sensor fraction of 5/13 starting ADP-free without regulator
and to have doubling time at least 35 times the observed halving time
of the phosphorylated pool. See fraction_readings. Thus at this
abundance scale a half-life below 30 seconds would meet the time test
for doubling times of at least 17.5 minutes, conditional on catalytic
activity carrying over. The allowed competition odds correspond to
probability 8/13 of phosphorylation before first ADP capture in the
closed competition. The two fractions have distinct meanings.
Joint experimental validation of the model hypotheses remains open.

## Proof

Use the potential of 203, with λ≤d by the stationary balance, so
e=max(0,(λ−N)/K)≤L. In the notation of [205](205_cycle.md) the time
identity gives w=λW and l.a/α+λT+w=1. Thus z=l.a+e≤G(1−w)+L.
The discriminant condition implies G≤2 and

    G w² − (2+L−G)w + 2(2−G−L) ≥ 0,
    z ≤ 2,     w/(2+w) ≤ (2−z)/4.

Indeed the last comparison follows after multiplication by 2+w.
The earlier flux bound v≤w(m+u)/2 applies since c*+y*+h*≤r*/2.
Keeping v in the denominator gives v/(m+u+v)≤w/(2+w).
This is the transfer share required by the gain proof of 203, with
the same occupancy correction and numerical bounds. See fraction_cost,
fraction_share and fraction_budget. No independent bound on transfer
turnover is needed.

## Exact example

Take m=E=1, R=35,

    rates=(950/67,1037,1658,1,1656,16470/2554,1,1645,2960/2479,1,35),
    x*=(67,1,1,10,2554,1,925,20)/100.

Then f=0.27. The new kinetic test passes, while the two alternatives
of 204 and the split exit test of 209 fail. The 6/5 competition,
turnover, removal, stock and fast cycle tests also fail.
See Fraction.balances and Fraction.separation. This example matches
two reported scales by construction. It does not estimate the rates
or show that either trace was observed.

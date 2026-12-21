# 200. Rapid cycling down to zero growth

Keep the measured abundance and equilibrium phosphorylation assumptions
of [199](199_return.md). Allow any m≥0. Take α≤5, d₀≤N and r₀=13R/30.
Drop the phosphate supply condition α(A+m)E≤m(R−r₀). Keep the four
return inequalities and 2α(A+m)E≤(11R/150−E)(m+v). Global asymptotic
stability and uniform attraction on compact sets hold for every admissible
start. For m>0 this means every nonnegative vector. For m=0 require the
prescribed totals and exclude the stationary fully phosphorylated corner.
[EnvZResidenceClass](../../../LeanTheory/Design/EnvZResidenceClass.lean),
return_class.

## Proof

On each admissible compact core the original pool_core estimate applies
before any integral gain argument. Indeed αE≤5E≤y*, so the potential
exists, and λ≤d₀≤N. Thus |r−r*|≤(2+α)E. Because
r*≥(1−f)R−E we have r≥7R/10−8E≥13R/30. On closed cores
positivity of free ADP-bound sensor follows from Core.adp, giving the
barrier required in pool_core. The fixed reference equilibrium itself
forms such a core. Use outside_of_floor and the centered argument
of 199. In the closed model the drift equation at the positive
equilibrium identifies y* with the set point, strictly below R.
Apply class_global. See EnvZResidenceGlobal.return_attractor.

## A sufficient test

Write q=2α(A+m). Under the same abundance and phosphorylation assumptions
it suffices that

    α≤5, d₀≤N, B≥q+0.15C, F≥23q, bR≥51q, J≥21q+I.

Use v=q and weights 1,1.15,1.10,1.05 (fast_cycle_global).
This test allows ADP release to stay positive at zero growth. The
comparisons are sufficient and have no direct restriction on the
OmpR-P association or removal catalytic rate. They still require an
equilibrium fraction in the stated range.

For m=0, E=1, R=30, f=1/5 use the equilibrium vector from 199 and

    (A,B,C,D,F,b,I,J,k,N,O)=(3,1068,2001,1,2000,800400/9599,1,2000,6000/5251,10,50).

closed_balances and closed_strict prove the new test and global stability,
with failure of the four earlier measured tests applicable at m=0.
The rates differ from 199. The two examples do not track a single
system across growth rates.

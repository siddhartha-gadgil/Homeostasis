# 226. Stability from two growing equilibria with aggregate observations

Take two positive equilibria with common positive growth rate m and
common positive kinetics. Totals may differ. From each use the sensor
total E, phosphorylated regulator pool P and complexes c,h. Set y=P−h.
Use primes on the second reading. Require y≠y′ and ch′≠c′h. Define

    o = (Pc′−P′c)/(ch′−c′h),
    L = o + ((E+y)y/h−(E′+y′)y′/h′)/(y−y′).

Then o=O/m and L>α=CF/[B(D+F)]. In particular the first equilibrium
is globally asymptotically stable with compact-uniform attraction for
all nonnegative starts if

    R≥35E,   8.4E≤P≤0.30R,   L E≤2 min(R/35,5P/42),   o≥29.

See growing_global in [EnvZGrowingPair](../../../LeanTheory/Design/EnvZGrowingPair.lean).
Thus L≤2 suffices for the competition comparison. No undiluted positive
reference, nucleotide distribution, absolute time unit or free sensor
reading is required. Complex resolution, common kinetics and separation
of the two readings remain substantial assumptions. Small denominators
can impair precision. These model identities do not establish joint
calibration or control errors in measurements.

## Cancellation

Jc=Oh+mP gives o by elimination. Define

    L=(m+C(F+m)/(D+F+m))/B.

Since Cz=(D+F+m)t, Bz=(A+m)a+mh and Ft=Jc+m(p+c), conservation gives

    m(E+y)+Oh = ma + mz+(F+m)t = ma+L((A+m)a+mh).

Now kay=(N+O+m)h implies

    (E+y)y/h=(L−o)y+(m+L(A+m))(N+O+m)/(mk).

Taking differences recovers the displayed L. It exceeds α because
m>0 and (F+m)/(D+F+m)>F/(D+F). See flux, exit_identity, mass,
line, bound_identity and upper_strict. Apply [222](222_scaled.md).

## Transfer to other totals and growth rates

For a target with growth n≥0 and the same kinetics, use its own E,R,P,
with R≥35E, P≤0.30R. Either row suffices for a positive equilibrium
with the prescribed totals, under the usual closed-class exception.

| Pool | Competition | Exit |
| --- | --- | --- |
| P≥8.4E | L E≤2 min(R/35,5P/42) | 29n≤mo |
| P≥7E | L E≤1.6 min(R/35,P/7) | 35n≤mo |

Only the aggregate pool and totals enter at the target. See
calibrated_global. Across growth conditions the test requires the
ratio of growth rates and unchanged effective rate constants.

[EnvZGrowingExample](../../../LeanTheory/Design/EnvZGrowingExample.lean)
checks pair_balances and pair_test. Only the regulator total changes,
with E=m=1. At R=35 the fraction is 0.27. Both steady states satisfy
all balances, L=1.605 and o=30. This is a constructed example.

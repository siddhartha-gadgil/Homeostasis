# 203. Global stability without a sensor occupancy measurement

## Theorem

For positive rates, E>0, m≥0 and a positive equilibrium with prescribed
totals assume

    R≥35E,   1/5≤f=(y*+h*)/R≤3/10,
    α=CF/[B(D+F)]≤2,   m(fR+E)/E≤N.

Then global asymptotic stability and uniform attraction on compact sets
hold on the admissible domain of [200](200_slow_growth.md).
See [abundance](../../../LeanTheory/Design/EnvZShareGlobal.lean).
This removes a*≥E/2 from [202](202_joint.md). Neither a measurement
of free EnvZ–ADP nor a comparison of catalytic flux with growth loss
is required. The last two inequalities are kinetic hypotheses, and
the abundance and phosphorylation measurements do not establish them.
At zero growth the load bound is automatic.

## Proof

Take the equilibrium potential as in [202](202_joint.md). It exists
since y*≥6E≥αE. Write z=l.a, so 0≤z≤2 and λ≤N. Hence l.extra=0.
Use the transfer lemma of 202 with b₀=1/4 since c*+y*+h*≤R/3.
It gives v≤(2−z)(m+u)/4. Thus the transfer share v/(m+u+v)
in the original finite-time feedback estimate is at most j=(2−z)/4.
See [feedback_share](../../../LeanTheory/Design/EnvZFeedbackInputs.lean)
and [endpoint_share](../../../LeanTheory/Design/EnvZSmallGain.lean).

On compact cores use the ordinary width (1+z)E to obtain free pool
bounds U=(1+z+ρ)E and V=(2+z)E with y*+E≤ρR. For the sensor norm
use the smaller width (1+z−2zD)E where D=max(0,h*/E−1/2)≤1/2.
Indeed when D>0 this is at least E+2z(E−a*−h*), admissible by
width_norms since λ≤N. The cost of slightly less free OmpR-P is
therefore offset by a smaller norm bound.

For each row below write A=a+tD and P=n+tD. The columns give
exact rational certificates, verified in
[cover, offset, band_gain](../../../LeanTheory/Design/EnvZShareNumbers.lean).

| f | ρ | Y | a | b | n | t |
| --- | --- | --- | --- | --- | --- | --- |
| .20–.206 | .235 | 6.5 | .15385 | .03734 | .1584 | .026 |
| .206–.22 | .25 | 6.71 | .1491 | .0381 | .154 | .025 |
| .22–.30 | .33 | 7.2 | .139 | .0426 | .1455 | .021 |

In each row y*≥(Y−D)E, aY≥1, t(Y−1/2)≥a, hence A≥E/y*.
Also b≥E/r*, A≤5b, A²+b²≤P² and P≥A. After scaling by E the
gain is bounded as follows, using 0≤z≤2 and 0≤D≤1/2.

    loopGain A b P j (1+z−2zD) 1 (1+z+ρ) (2+z)
       ≤ (1.5−D)A + 6.5b + P(3+ρ)
       ≤ 1.5a + 6.5b + n(3+ρ) < 1/1.012.

The second comparison uses t(4.5+ρ)≤a. Apply endpoint_share with
c=1.012 and [from_endpoints](../../../LeanTheory/Design/EnvZSectorGlobal.lean)
for convergence and the exclusion of excursions.

## Exact example

At m=E=1 and R=35 take, in index order,

    k=(360,42,84,1,82,820/279,1,80,74900/641,10,100/59),
    x*=(.01,.1,.1,.1,27.9,.1,6.41,.59).

Then f=.2 and only 1% of the sensor is free EnvZ–ADP. Catalytic
removal is 1 versus free OmpR-P dilution of 6.41. The explicit
α≤6/5, turnover, removal, stock, fastCycle and variable-weight return
tests fail. See trace_balances and trace_separation in EnvZShareGlobal.
The example establishes mathematical coverage without a physiological fit.

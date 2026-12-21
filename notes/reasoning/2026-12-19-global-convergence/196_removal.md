# 196. A stability test using only growth and removal kinetics

Use the positive equilibrium, abundance and phosphorylation assumptions
of [181](181_turnover.md). Let R be total regulator, E total sensor,
f=(y*+h*)/R, R≥30E and 1/5≤f≤3/10. Set

    d = m(fR+E)/E,    K = N+O,    w = (O+d)/K.

The following single inequality suffices for the full global asymptotic
stability and compact uniform attraction conclusion of measured_global,
measured_stable and measured_uniform, with the same admissible starts.

    (d + k fR w)/A + max(0,w−1) ≤ 6/5.

Only ADP release A, OmpR-P association k, dissociation N and catalytic
removal O are needed in addition to growth and the measured pools.
The other rates still influence the equilibrium fraction. A transient
fraction or measurements pooled across incompatible conditions do not
supply the hypotheses.

## Proof

[EnvZRemovalTest](../../../LeanTheory/Design/EnvZRemovalTest.lean),
removal_potential. For α≤6/5, equilibrium_potential applies since
αE≤y*. Otherwise the test implies ky*O/K≤6A/5≤Aα, so potential_exists
applies. The exact balance λE=m(y*−L*) and L*≥−E give λ≤d.
The ADP equation gives A l.a=λ+ky*(O+λ)/K. Both contributions to
l.a+max(0,(O+λ)/K−1) are increasing in λ. Insert d and fR to get the
required bound. The measured_test proof uses the zero interpolation
parameter, just as for turnoverTest. This works also for m=0.

For D≥d it suffices that D≤N+K/5 and D+(6/5)k fR≤A (removal_pair).
When fR≤12E, take D=13m. Under the closed assay hypotheses of
EnvZComparisons.half_life and unchanged O, doubling time at least
65 times the half-life implies the first comparison (removal_time).
The ADP release comparison remains a separate hypothesis.

## Strict extension

[EnvZRemovalExample](../../../LeanTheory/Design/EnvZRemovalExample.lean)
proves fastBranch_balances, fastBranch_test and fastBranch_strict.
For 0<u≤1/1000 and m=E=1, R=30, f=1/5 use

    (a,z,t,p,r,c,y,h)=(u,u,u,1−5u,24−u,u,6−u,u),
    (A,B,C,D,F)=(100,102,(7+48u)/u,1,(7+46u)/u),
    (b,I,J)=((6+52u)/((1−5u)(24−u)),1,(6+50u)/u),
    (k,N,O)=(61/(6−u),10,50).

All eight balances hold. The new test succeeds while α≥1/(20u),
ν≥1/u and all three previous measured-pool tests fail. This is a
mathematical family of models, without a claim of physiological calibration.

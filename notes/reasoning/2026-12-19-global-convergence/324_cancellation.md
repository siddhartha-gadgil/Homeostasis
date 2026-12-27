# Cancelling removal flux and using an OmpR reserve

Keep the notation of 323, with P=max(FJ/(F+J+m),JO/(J+m)).
All rates, totals and dilution m are positive. Stability here means
global asymptotic stability from all nonnegative starts and uniform
attraction on compact sets at fixed parameters.

**Theorem (all totals).** Stability holds if P ≤ O+m and

    2[A(A+B)+BP] ≤ m².

For O≥2m, A=m/2, 4B(O+m/2)≤m² and min(F,J)≤O, this applies
but the main test of 323 fails. The factor AQ of that test has been
replaced by A(A+B). Removal speed still enters P. See cancellation
and fast_removal in RadiiCancel.

**Theorem (abundance).** Write f for any upper bound on F/m and take
M≥f. Stability holds if

    2[A(A+B)+BmM] ≤ m²,     2[A(f−1)+Bf] ≤ m,
    fE(O/m−M) ≤ (M−f)(R−fE).

In particular at R≥35E it suffices that

    A≤0.1m, B≤0.21m, F≤1.8m, O≤10m.

Use f=9/5, M=20/9. In the last inequality the left side is at most
14E and the right side at least (19/45)(166/5)E. See excess and
thirty_five in RadiiExcess. This test leaves the other seven rates
unrestricted, including transfer catalysis. It needs no occupancy
or output measurement. Slow autophosphorylation limits both the
phosphorylated sensor pool and depletion of free regulator, so the
abundance comparison limits feedback even for fast association.
This supplies the slow end missing from 322 at 35-fold abundance,
with no effective ATP capture restriction. The two results address
different ranges and leave gaps. The four kinetic bounds are model
hypotheses without joint experimental support. There is no claim of
a specific output fraction.

## Proof

Use the six nodes of 323 and X=Δ(a+h). In this note write L=O/m
and t=O/A. For the all-totals test take M=P/m and use the original
six radii, with L=Q/m since P≤O+m. Add a seventh node

    v=u₆−tX,    w₇=t−L.

The margin implies A<m, hence w₇>0. The drift before common
translation and dilution is

    H₇=tB(u₁−u₄)+(A+B)(u₆−v).

Indeed the removal term O(u₅−u₆) cancels. Maximize the normalized
separations of all seven nodes. The pair 6,7 already controls |X|
since w₆+w₇=t. At a positive maximum s every pair of old nodes
has strict separation by 323. If an old node reaches its upper
endpoint and v its lower endpoint, then

    u₆−v > (t−2L)s,     u₁−u₄ > −(2M+1)s.

Thus H₇>−mw₇s using (m+2(A+B))L≤t(m+A−2BM), exactly the
margin in the theorem. This contradicts stationarity of the pair.
Reflect signs for the reverse case. This proof uses the non-strict
old upper drift bounds and strict old pair separations, without
requiring the feedback hypothesis of 323. See RadiiShift, RadiiAugment.

For the abundance theorem suppose first O/m≥M. Use the same proof
with radii (M+1,M+d,M,M,L+1,L), where d=(f−M)/(1+f).
The second node satisfies F(1−d)≤m(M+d). At the third node the
drift upper bound is b[r*·d+p(L−M)]s, where r* is free regulator
at equilibrium and p is current free phosphorylated EnvZ.
The balance of p+c+y+h gives r*≥R−fE. At a maximum of p+c
on the core, 0=F times ATP-bound EnvZ − Jc − m(p+c), giving
(1+f)p≤fE throughout. Thus the drift upper bound is nonpositive
by the abundance comparison. Other rows are unchanged. See RadiiSupply.

If O/m≤M then P≤max(F,O)≤Mm. For P≤O+m apply the all-totals
test above. Otherwise P≤F≤fm and Q=P−m≤(f−1)m. Apply 323
with the second kinetic bound.

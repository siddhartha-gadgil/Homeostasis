# Slow transfer with nonvanishing equilibrium flux

[stock_global](lean/NetSlowCoreStockGlobal.lean) turns the conditional
entropy test into a global stability theorem with static hypotheses.
Use the rates (A,B,C,D,F,b,I,J,K,N,O) and the conventions in
[373](373_storage.md) and [374](374_gain.md). Here a,z,t,c,y,h are
actual concentrations. Take a steady reference v in the class. Write
T = a+z+t+h+y and let

    f = 1/O, d = 1/A, g = (1+B d)/C, r = (1+D g)/F,
    P = J (c* + T*),
    M = [f Y + (r+g+d+f+f factor) ((r+g)m E+(r+g+f) P)] / min(r,f).

Here Y is the closed set point and factor = 1 + CF/[B(D+F)] + O/(N+O).
Stars denote v. Choose positive l,H satisfying

    l ≤ K a* ≤ H,  l ≤ K y*,  m ≤ H,  K M ≤ H,
    4 H l ≤ K J (c*−M),    K J M ≤ O l.

If the effective transfer speed η is below bandCut(k,l,H), the
fixed class is globally asymptotically stable under the same growth
and initial-state conventions as in 373. No trajectory bound is an
input. The cutoff depends on A,B,C,D,F,N,O,l,H alone.

## Derivation

At a transfer-complex extremum, c > c*+T* would make both free
reactants smaller than at v by conservation, contradicting zero
complex velocity. Thus Jc ≤ P. At a maximum of the weighted sum
read(r,g,d,f)+fy the binding terms cancel. The earlier active bound
y ≤ Y + factor (a+z+t+h) gives T ≤ M there in weighted coordinates,
and the choice of denominator gives T ≤ M everywhere. Reversing the
extremum comparison yields c ≥ c*−M. See [Stock](lean/NetSlowCoreStock.lean)
and [StockCap](lean/NetSlowCoreStockCap.lean).

At a free-output minimum, Jc ≤ (Ka+m)y ≤ 2Hy, hence Ky ≥ 2l.
At a pooled-output minimum, for s=y+h−h*,

    (O+m)s = O y + m y* + J(c−c*).

Thus Ks ≥ l, making the logarithmic storage regular on the core.
See [StockFloor](lean/NetSlowCoreStockFloor.lean).

With w=ACF set

    δ = min(l,w,BCF,BDF,wN/H),    Q = 3H+N+O,
    e = δ/(δ/2+Q+Q²/δ),    D₀ = e δ/2,
    C₀ = 3BF+4BD+w(2+H/O)/l+e,    bandCut = D₀/(21 C₀).

For the test in 374 take ε=Ke, damping constant K D₀ and
L=K C₀²/D₀. Young's inequality bounds both mixed terms in the
corrected loss. Log concavity bounds |log(s/y)| by K|h−h*|/l.
See [BandLoss](lean/NetSlowCoreBandLoss.lean),
[BandFeed](lean/NetSlowCoreBandFeed.lean),
[BandGain](lean/NetSlowCoreBandGain.lean) and
[BandGlobal](lean/NetSlowCoreBandGlobal.lean).

## A family with unbounded totals

[pair_global](lean/NetSlowCoreStockExample.lean) sets every rate to one
except I,J and m=0. For every I>0 choose

    E=7+I/J+1/J,   R=3+1/J,
    v=(2,2,1,1+I/J,1,1/J,1,1).

The [reference](lean/NetSlowCoreStockFamily.lean) has Jc*=1 and
M=55+378J. Take H=60, l=1/500. The theorem holds for all
0<J<min(1/30000,bandCut). This positive cutoff is independent of I.
Even I=J is allowed, so neither small equilibrium flux nor a positive
uniform lower bound on I+J is needed here. The family illustrates
sequestration of a growing pool of complex sustaining finite throughput
as catalytic transfer slows. Its totals diverge and its cutoff is
conservative. It gives no evidence that a measured cell lies in this
regime. The general all-rate problem remains open.

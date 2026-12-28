# Excluding vanishing equilibrium output on the scarce sensor axis

In the exchange window P, [floor_uniform](lean/NetSlowCoreAxisFloorUniform.lean)
provides ε>0 such that for every positive equilibrium with prescribed
totals, at any nonnegative growth,

    K E < ε(N+O),     K y* < ε(N+O)

imply global asymptotic stability. The second test uses free OmpR-P
at equilibrium, allowing the total regulator pool to be large.
At zero growth y*=Y precludes the second hypothesis by construction.
The point is to exclude the endpoint y*/Y→0 from the remaining
positive-growth problem of [125](125_uniform_axes.md).

Write L=N+O and assume failure. By [401](401_regulator.md), KR/L
is bounded below. Thus for small ε, r*≥R−E−y*≥(R+E)/4.
By [396](396_uniform_slow.md) we can take a common d>0 satisfying
the bounds in 401 and 4d≤min(J,bJ(R+E)/(I+J)).
By [400](400_center.md), mL≤BKE where B=centerLimit(P).
Take ε so small that 2m≤d and 16y*≤Y.

The [first weighted inequality](lean/NetSlowCoreAxisDrainDrift.lean)
of 401 requires only 16y≤Y at the point of evaluation. Thus at
equilibrium dZ*≤mE+Jc*. Also dp*≤2Jc* since bJr*≥d(I+J)
and bp*r*=(I+J+m)c*. With dc*≤Jc* and Z*+p*+c*=E this gives
[dE≤8Jc*](lean/NetSlowCoreAxisFloorFlux.lean). On the other hand,

    Lh*≤KE y*,   Jc*=(O+m)h*+m y*.

Consequently [dL≤8(O+m+B)K y*](lean/NetSlowCoreAxisFloorOutput.lean),
contradicting sufficiently small ε. The lower bound is conditional on
failure, not a universal physiological lower limit on output.

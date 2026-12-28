# A linear comparison with effective transfer

[An all-totals theorem](lean/NetSlowCoreThinOffsetGlobal.lean).
For each exchange window P as in [389](389_closed_uniform.md),
there exists δ>0 such that at positive dilution and arbitrary
positive totals the equilibrium is globally asymptotically stable
on the prescribed class whenever

    η < δ,     driftCost(2P) η ≤ m + Kβa*.

Here η=min(J,b(E+R)J/(I+J)), β=O/(N+O) and a* is equilibrium
ADP-bound EnvZ. The right side sums dilution and the effective
removal coefficient at equilibrium. Both can go to zero, including
along families where each is proportional to η. The constant is
conservative and the proof gives no uniform relaxation time.

## Removing the direct response of the removal complex

Write u=y+h for pooled output, j=Jc, x=a+h, V=x+z, Z=V+t.
Set s=Ka*/(N+O+Ka*). Subtract s Δu from each of Δh, Δx, ΔV, ΔZ,
denoting the results by H,X,V₁,Z₁. This preserves the differences,
in particular X−H=Δa. Put f=s(O Δh−Δj). The exact equations are

    H' + mH = Ky(X−H) − (N+O+Ka*)H + f,
    X' + mX = A(H−X) + B(V₁−X) + f,
    V₁' + mV₁ = C(X−V₁) + D(Z₁−V₁) + Δj + f,
    Z₁' + mZ₁ = F(V₁−Z₁) + Δj + f.

The [signed maxima](lean/NetSlowCoreThinOffsetPeak.lean) satisfy
the corresponding upper inequalities. If |Δj|≤L and |f|≤W, the
last three imply that the absolute peak of X exceeds that of H
by at most (spanCost(P)+P)(L+W). The first and y≤2Y now give
[the sensor estimate](lean/NetSlowCoreThinOffsetBound.lean)

    |Δa| ≤ 2 offsetCost(P)(L+W),
    offsetCost(P) = (2P⁴+1)(spanCost(P)+P)+P.

## Absorbing the residual

Let w=m+Kβa*. Since s≤1 and sO≤w, one can
[take](lean/NetSlowCoreThinOffsetFlux.lean) W=w max|Δh|+L.
Under the smallness hypotheses of [390](390_damped_recovery.md),
L=ηM and max|Δh|≤swingCost(P)dM. Since KβY≤P⁵, any M>0 forces

    w < 4P⁵ offsetCost(P)(2η + w swingCost(P)d).

Set driftCost(P)=16P⁵ offsetCost(P). Choosing d small enough
that driftCost(P) swingCost(P)d≤1 gives
[w < driftCost(P) η](lean/NetSlowCoreThinOffsetScale.lean).
For the global theorem use the enlarged window 2P to accommodate
y*≤2Y. Under a hypothetical failure, [388](388_thin_failure.md)
applied with a still larger window guarantees Z≤dY on the core
including the equilibrium, hence y≤2Y. All smallness requirements
then follow upon reducing δ. The remaining positive-growth
regime in [123](123_uniform_slow.md) has w=O(η).

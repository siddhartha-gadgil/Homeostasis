# Extracting the last exponential stage directly from the circuit

Use the five normalized readings of [425](425_first_sign.md), with input
$x=X_0$, capacity vector c, balanced weights W, gains Z,T,I,J and
stage durations U,V. Let $ρ=B+C+m$. The returning signal z is the
weighted mean of X with weights $W_{0i}/A$.
Multiply the balances by $α=(0,C,B+C,B+C,B+C)$. The resulting
[dual weights](lean/NetSlowCoreAbundantFisherWeights.lean) are
```
((B+m)A, m C Z, (B D+m(B+C))T, m(B+C)U I, (B+m(B+C)V)J).
```
Their sum is $ρA$. The corresponding mean w satisfies
$z'=ρ(w-z)$ by the [routing identity](lean/NetSlowCoreAbundantFisherRoute.lean).
No division by either transfer duration is needed.

For any differentiable convex cost F on a reading and its speed, the
[upstream storage](lean/NetSlowCoreAbundantFisherTransfer.lean)
$Σα_i c_i F(X_i,X_i')/(ρA)$ has derivative at most $F(x,x')-F(w,w')$.
Apply the tangent inequality on each edge and once at the weighted
mean w. This proves the required contraction for entropy, temporal
Fisher information and squared readings. [Smoothness](lean/NetSlowCoreAbundantFisherSmooth.lean)
and the differentiated routing identities hold even at zero capacity.

Write E,Q for derivatives of upstream entropy and information storage
augmented by the corresponding costs at z divided by ρ. Put
$D=(x-z)\log x$, $I=x'^2/x$, $J_0=I-z'^2/z$. The
[combined estimates](lean/NetSlowCoreAbundantFisherCombine.lean) give
```
E ≤ D,   Q ≤ J₀,
I ≤ 3ρ²(D−E) + 3(J₀−Q)/2 + Q + H,
(x−z)x'/x ≤ ρ(D−E) + R.
```
Here H is the derivative of $ρzG(w/z)$ from [435](435_smooth_filter.md)
and R that of $(x-z)\log x-φ(x)+φ(z)$. The
[linearized estimates](lean/NetSlowCoreAbundantFisherQuadratic.lean)
use quadratic costs. For $η=1/(N+O+m)$, $σ=1/(N+O+m+A/3)$
and $δ=η-σ$, the [combined sign](lean/NetSlowCoreAbundantFisherBudget.lean)
uses $3δ=Aησ$ and $ρ≤N+O+m$.

These estimates still need to be assembled into the storage derivative
for the binding equation in [434](434_exit_shift.md).

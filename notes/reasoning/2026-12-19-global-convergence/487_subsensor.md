# 487. Convergence with less regulator than sensor

**Theorem** ([trade_global](lean/NetSlowCoreBoundaryWindowMobileTrade.lean)).
For positive rates and totals let b_eff = bJ/(I+J). Assume

    B ≥ 20 max(A,F),   D+F ≥ 2C,   min(J,O) ≥ 20F,
    R ≥ (10/9)Y + E/2 + 4F/b_eff.

Then for every m ≥ 0 the positive equilibrium is globally asymptotically
stable with compact uniform attraction at fixed parameters. As usual
all nonnegative starts qualify at positive growth. At zero growth prescribe
the totals and exclude the absorbing corner.

This complements 486. For example, when Y ≤ 0.09E and b_eff E ≥ 20F,
R ≥ 0.8E suffices. Thus in this regime even fewer regulator molecules
than sensor molecules suffice in the model. No conclusion about
physiological copy numbers or a stability transition is implied.
At a large threshold the additive reserve in 486 can be preferable.

## Proof

Set q=F, Q=F(1+I/J), α=CF/(B(D+F)), τ=D/(D+F), β=O/(N+O).
Write a,z,t,p,r,c,y,h for the physical concentrations. On an invariant
core let P* be the maximum of the [weighted sum](lean/NetSlowCoreBoundaryWindowMobileCarry.lean)

    P = p+(1−J/(10(I+J)))c + (2(1−τ)+2α)t + 2αz.

Minimize W_d from 471 with d=0.9β. Unless its minimum is at least
E+R, the derivative there gives y ≤ (10/9)Y and
Oh/10 ≤ αAa ≤ FE/40, so h ≤ E/80. See [store_low](lean/NetSlowCoreBoundaryWindowMobileStore.lean).
Using P* ≥ p+0.9c+(1−τ)t at this point yields

    W_d ≥ E+R−(10/9)Y−P*−9E/80.

Apply the minimum argument for r−p in 486 to this sharper lower bound.
At that minimum 20h ≤ t ≤ E/3. Therefore throughout the core

    r−p ≥ R−(10/9)Y−P*−0.16E.

At a maximum of P the [derivative](lean/NetSlowCoreBoundaryWindowMobileCharge.lean)
is given by

    (∂+m)P = 2α(Aa+mE) − (1+2α)Ft − (0.9−2α)Jc
             − Jbpr/(10(I+J)).

If P* ≥ E/20, use 2α ≤ 1/20 and αA ≤ F/40 to get

    Ft + 0.85Jc + b_eff pr/10 ≤ Fa/20.

Thus t ≤ a/20, 340c ≤ a, and P* ≤ p+0.11E at this peak.
Combining with the lower bound on r−p gives br ≥ 4Q at the peak.
Consequently p ≤ E/8 there, so P* ≤ 0.235E in either case.
Reinsert this into the difference estimate to get the [uniform lower bound](lean/NetSlowCoreBoundaryWindowMobileFloor.lean)
br ≥ bE/10+4Q everywhere. The equilibrium satisfies br* ≥ 0.45bE+4Q.

Finally put X=bE, s=X/10+4Q. The [pool estimate](lean/NetSlowCoreBoundaryWindowMobilePeak.lean)
from 484 gives 3s(bp) ≤ QX+sX/20.
Completing the square using (X−17.5Q)² ≥ 0 gives
3bp ≤ 0.17X+Q. Thus 180bp ≤ 23(br*−4Q/3).
This [comparison](lean/NetSlowCoreBoundaryWindowMobileTrade.lean)
suffices in the fast donor row. It also yields p ≤ r* everywhere,
which replaces the old use of E ≤ r* in the tilted regulator estimates.

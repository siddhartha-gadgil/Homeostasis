# 491. Joint capture and transfer bound at any positive excess

**Theorem** ([joint_excess_global](lean/NetSlowCoreBoundaryWindowMobileTrade.lean)).
Take positive rates and totals. Let δ > 0 satisfy R ≥ Y+δ. Put
L = max(δ,7E,2Y/9+E), b_eff = bJ/(I+J). Suppose

    B ≥ 20 max(A,F),   min(J,O) ≥ 20F,
    3CL² ≤ δ²(D+F) min(1, δ b_eff/(8F)).

Then for every m ≥ 0 the positive equilibrium is globally asymptotically
stable with uniform attraction on compact sets of admissible starts.
At positive growth take any nonnegative start. At zero growth prescribe
the totals and exclude the absorbing corner.

The last comparison allows even very inefficient transfer when ATP
capture is sufficiently slow. It retains a restriction on their ratio
when δ b_eff < 8F. Since Y depends on C, changing C can change δ.
The conclusion concerns the model and gives no measured range or
uniform convergence speed as either rate tends to zero.

## Proof

In the [joint theorem](lean/NetSlowCoreBoundaryWindowMobileTrade.lean) set
ε = δ/L and ξ = min(1,δ b_eff/(8F)). Then

    3C ≤ ε²ξ(D+F),   R ≥ Y+7εE,
    R ≥ (1+ε/9)Y+εE/2+4ξF/b_eff.

Use θ = εξ in the occupancy argument. Unlike 490 we now allow ξ < 1.
The [carry bound](lean/NetSlowCoreBoundaryWindowMobileFloor.lean)
still gives p ≤ P ≤ 0.235εE everywhere on the invariant core.
The equilibrium satisfies r* ≥ R−Y−εE/20 ≥ 6.95εE. Hence 26p ≤ r*.

This last inequality works on both sides of the binding split.
Write Q = F(1+I/J). If 20br* ≥ 39Q then
180bp ≤ 23(br*−4Q/3), as needed in the [fast row](lean/NetSlowCoreBoundaryWindowMobileQuick.lean).
If 20br* ≤ 39Q then (27/2)bp ≤ Q+br*/20 as needed in the
[complex deviation estimate](lean/NetSlowCoreBoundaryWindowMobileFree.lean),
and 6.5p ≤ r* supplies the [slow sign test](lean/NetSlowCoreBoundaryWindowMobileSlow.lean).
Thus the proof can use a small phosphorylated donor pool even when
the total sensor pool is large.

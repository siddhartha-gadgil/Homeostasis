# 488. Global convergence with a variable regulator reserve

**Theorem** ([scaled_global](lean/NetSlowCoreBoundaryWindowMobileTrade.lean)).
Let all rates and totals be positive, b_eff = bJ/(I+J), and 0 < ε ≤ 1.
Assume

    εB ≥ 20 max(A,F),   D+F ≥ 2C,   ε min(J,O) ≥ 20F,
    R ≥ (1+ε/9)Y + εE/2 + 4F/(ε b_eff).

For every dilution m ≥ 0 the positive equilibrium is globally
asymptotically stable with uniform attraction on compact subsets of
admissible starts at fixed parameters. At positive dilution all
nonnegative starts qualify. At zero dilution fix the totals and
exclude the absorbing corner. Taking ε = 1 recovers 487.

**Corollary** ([excess_global](lean/NetSlowCoreBoundaryWindowMobileTrade.lean)).
For any δ > 0 with R ≥ Y+δ put L = max(δ,2Y/9+E).
Sufficient conditions are

    δB ≥ 20L max(A,F),   D+F ≥ 2C,   δ min(J,O) ≥ 20LF,
    δ² b_eff ≥ 8FL.

Indeed take ε = δ/L. The first two reserve terms beyond Y together
cost at most δ/2 and the transfer term costs at most δ/2.
Thus a smaller excess is allowed when capture and catalysis are
sufficiently rapid and transfer binding is efficient. Near the
threshold the sufficient effective binding rate grows quadratically
in inverse excess at fixed E,Y,F. This gives no instability criterion
and makes no claim about measured rates or stability at R = Y.

## Proof changes from 487

Write α = CF/(B(D+F)), τ = D/(D+F), β = O/(N+O), Q = F(1+I/J).
The scaled inequalities give α ≤ ε/40 and αA ≤ εF/40.
Use the [adjusted store](lean/NetSlowCoreBoundaryWindowMobileStore.lean)
with weight (1−ε/10)β. At a low minimum, y ≤ (1+ε/9)Y and
80h ≤ εE. Use the [weighted pool](lean/NetSlowCoreBoundaryWindowMobileCarry.lean)

    P = p+(1−εJ/(10(I+J)))c + (2(1−τ)+2α)t + 2αz.

Writing P* for its maximum, the difference bound becomes
r−p ≥ R−(1+ε/9)Y−P*−0.16εE.
At a [peak](lean/NetSlowCoreBoundaryWindowMobileCharge.lean)
with P* ≥ εE/20 one has

    Ft + 0.85Jc + ε b_eff pr/10 ≤ εFa/20,
    P* ≤ p+0.11εE.

Hence εbr ≥ 4Q there and 8p ≤ εE. In both peak cases P* ≤ 0.235εE.
The [free regulator floors](lean/NetSlowCoreBoundaryWindowMobileFloor.lean)
are br ≥ X/10+4Q' and br* ≥ 0.45X+4Q' with X = εbE and Q' = Q/ε.
In the pool estimate Q'X = QbE and 20F ≤ εJ supplies the remaining
factor. The scalar comparison of 487 applies unchanged with X,Q'.
Finally Q' ≥ Q gives the required donor comparison.

# 489. Slow ATP capture can replace faster catalytic exits

**Theorem** ([weak_capture_global](lean/NetSlowCoreBoundaryWindowMobileTrade.lean)).
For positive rates and totals, 0 < ε ≤ 1, and b_eff = bJ/(I+J), assume

    B ≥ 20 max(A,F),   2C ≤ ε²(D+F),   min(J,O) ≥ 20F,
    R ≥ (1+ε/9)Y + εE/2 + 4F/(ε b_eff).

Then for every m ≥ 0 the positive equilibrium is globally asymptotically
stable with uniform attraction on compact sets of admissible starts.
At positive dilution all nonnegative starts qualify. At zero dilution
prescribe the totals and exclude the absorbing corner.

Thus with ADP capture and catalytic exit comparisons held fixed, a smaller
reserve can be justified by restricting ATP capture relative to ATP
dissociation and phosphorylation. The effective transfer term remains.
Changing ATP capture also changes Y. These sufficient inequalities carry
no assertion about rates in vivo.

**General theorem** ([occupancy_global](lean/NetSlowCoreBoundaryWindowMobileTrade.lean)).
Use the same abundance condition, the three comparisons of 485, and
0 < θ ≤ 1. With α = CF/(B(D+F)) assume

    3C ≤ θ(C+D+F),   20θF ≤ ε min(J,O),
    40α ≤ ε,   40αA ≤ εF,   800αA ≤ ε²O.

At a maximum of ATP-bound EnvZ t, its balance gives
(C+D+F)t ≤ C(z+t) ≤ CE. Thus 3t ≤ θE throughout the invariant core
and at the equilibrium. At a minimum of r−p we have Oh ≤ Ft, hence
60h ≤ εE. At equilibrium the same bound holds for h and for the
transfer complex c. See the [occupancy and exit bounds](lean/NetSlowCoreBoundaryWindowMobilePeak.lean).
At the low store minimum, εOh/10 ≤ αAa gives 80h ≤ εE directly.
The donor pool inequality becomes 3Jsp ≤ (I+s+J)FθE. Use θ ≤ 1 on
the I+J term and 20θF ≤ εJ on the s term. The rest follows as in 488.

Taking θ = 1 gives 488 under its stated hypotheses. For the new
theorem use θ = ε. Indeed (3−ε)ε ≤ 2 since (1−ε)(2−ε) ≥ 0,
so 2C ≤ ε²(D+F) implies 3C ≤ ε(C+D+F).
Also 40α ≤ ε² and 40αA ≤ ε²F by the ADP bound.

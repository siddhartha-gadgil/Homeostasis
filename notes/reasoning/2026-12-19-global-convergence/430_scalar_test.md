# Only one coefficient requires a test

[GrowthTest.scalar_global](lean/NetSlowCoreAbundantJetScalar.lean)
reduces the 36 conditions of [429](429_growth_table.md) to **one**
for all positive rates. The same abundance threshold, binding
alternatives and initial data apply. Write p and b for the
coefficients in s of (s+N+O)Zs and Q respectively. The entire table
is [equivalent](lean/NetSlowCoreAbundantJetSingle.lean) to

    p₂ b₁ − p₁ b₂ − p₃ b₀ ≥ 0.

This is d₂ at m=0. A single low-order calculation in the undiluted
model suffices to test the whole family of growth rates. The
equivalence is between sufficient tests and does not imply failure
of stability when this number is negative.

For Mᵢⱼ=pᵢbⱼ−pⱼbᵢ the [table reduction](lean/NetSlowCoreAbundantJetSix.lean)
uses Mᵢ₀,M₆ⱼ≥0 and six elementary positive expansions to leave six
inequalities. Four more follow by [subtracting squares](lean/NetSlowCoreAbundantJetSquares.lean)
and checking that all residual monomial coefficients are nonnegative.
The [penultimate inequality](lean/NetSlowCoreAbundantJetPenultimate.lean)
M₃₁≥2M₄₀ uses S=C+D+F, R₀=CF, S²≥4R₀. In addition to
AN O(CU−FV)² and ABC((FU−OV)²+(FV−OU)²), subtract A times

    (O−R₀OUV)² + R₀(2−OU−OV)²/2
    + (R₀U−SOV/2)² + (R₀V−SOU/2)² + R₀O²(U−V)²/2
    + (S²−4R₀)(1+3O²(U²+V²)/4).

Again every residual coefficient is nonnegative. The last remaining
condition is M₂₁≥M₃₀ as p₀=0. The expansions and inequalities are
all proved directly in Lean.

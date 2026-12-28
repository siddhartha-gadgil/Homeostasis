# Transfer at high regulator abundance

[abundant_reduction](lean/NetSlowCoreAbundantReduction.lean) proves
the initial high-abundance estimates of [127](127_finite_abundance.md)
without normalizing E. Use the window of [411](411_uniform_axes.md)
and its positive-equilibrium convention. Put

    ℓ=(bR+I+J)/(bRJ),   τ=1/(bR+I+J),   j=Jc,   e=(r/R−1)p.

There is L>0 depending only on the window. For every δ>0 and
sufficiently large R/E, failure of global asymptotic stability implies

    0<4τ≤ℓ≤L,    Y≤δR,    r≥(1−δ)R,
    |e|≤δE,      |Δe|≤δ max(|Δp|,|Δr|)

on any admissible compact invariant core and between any two of
its points. In the [exact equation](lean/NetSlowCoreAbundantLag.lean)

    ℓ(j+τ(j'+mj)) = p+c+e

the error thus vanishes on the sensor scale and on the deviation
scale, even for arbitrarily fast binding. The equilibrium may be
adjoined to the core for comparison.

Indeed [411](411_uniform_axes.md) bounds Y/E on failure. The
[integrator and totals](lean/NetSlowCoreAbundantFree.lean) give
R−r≤BE throughout, hence the [product error](lean/NetSlowCoreAbundantError.lean)
has deviation bounded by (B+1)E/R times the maximum input deviation.
By [396](396_uniform_slow.md) the effective speed is at least s>0,
so ℓ≤3/s when R≥E. This does not yet bound ℓ away from zero.

# Global stability for slow effective transfer at arbitrary supply

[all_supply](lean/NetSlowCoreAllSupply.lean) proves the fixed-seven-rate
theorem of [78](78_uniform_transfer.md). Fix any positive rates A,B,C,D,F
for the sensor chain and N,O for dissociation and catalytic removal.
There is δ>0 such that

    η = min(J,b(E+R)J/(I+J)) < δ

implies global asymptotic stability for all positive b,I,J,K, all positive
totals E,R and every m≥0 under the following conventions. At m>0 every
nonnegative start is allowed, even with different initial totals. At m=0
assume R>Y, impose the prescribed totals and exclude the absorbing corner.
The conclusion includes Lyapunov stability and uniform attraction on compact
sets of admissible starts. The closed equilibrium construction now requires
only positive rates and the threshold and total conditions
([closed_exists_pos](lean/NineEquilibrium.lean)).

Thus sufficiently slow catalysis alone guarantees stability uniformly
in protein dosage. For faster catalysis the binding criterion depends
on dosage. Neither bounded synthesis nor bounded flux is required. The
result concerns convergence, not the displacement of the adapted output.
The compactness step is nonquantitative. There is no calibrated cutoff
or claim that measured cells satisfy it.

## Bounded growth and large supply

Let W=mE+Jc*, with stars denoting equilibrium. Bound m by G and take η
small depending on G and the seven rates. The equilibrium equations give

    (B+C+m)z* ≥ W,  Bz* = (A+m)a* + mh*,  Oh* ≤ Jc* ≤ ηE.

If 2(B+C+G)η ≤ BO, then W ≤ L a*, L=2(B+C+G)(A+G)/B.
Also Ky* ≤ L(1+N/O), using Ka*y* ≤ Jc*(1+N/O).
See [base_supply](lean/NetSlowCorePeakSupply.lean).

For KW≥1 the earlier weighted stock estimate gives
T ≤ D₀(W+ηT*) with D₀=[stockSlope](lean/NetSlowCorePeakStock.lean)
depending only on the seven rates. Adjoin the equilibrium to the core
and take D₀η ≤ 1/2. Then T and T* are both at most 2D₀ W, so the
maximum five-coordinate deviation M satisfies M ≤ 4D₀ L a* by
[peak_mass](lean/NetSlowCorePeakMass.lean).

For M>0, normalize all deviations by M and use the notation of
[379](379_clipped_energy.md). Put p=min(2,a*/M), so p has a fixed
positive lower bound. By [378](378_product_peak.md),
|Ka Y|≤C₀=linearCost+Ky*. Write P=Ka*. If a*≥2M, then Ka≥P/2,
giving |Y|≤2C₀/P. Otherwise Y≥−2C₀/P by nonnegativity. In both
cases x+p≥0 and (x+p)Y≤6C₀/P. At a pooled-output minimum,
U≥−2C₀/P−η/O. See [clip_scalar](lean/NetSlowCorePeakScalar.lean)
and [clip_rows and clip_pool](lean/NetSlowCorePeakRows.lean).
For KW sufficiently large, P≥KW/L is large enough to invoke the
compact energy obstruction of 379. [peak_collapse](lean/NetSlowCorePeakCollapse.lean)
then makes each admissible compact core a singleton. For the remaining
bounded KW apply [377](377_bounded_throughput.md). This proves
[bounded_growth](lean/NetSlowCorePeakGlobal.lean).

## Removing the bound on growth

For η≤1 write R₀=A+B+C+D+F+O+1. At absolute extrema of the deviations
in a+h, y+h, z and t, each deviation is bounded by R₀M/m. Indeed the
binding terms cancel in the pooled coordinates and |Δj|≤ηM.
At an absolute extremum of Δh the binding equation bounds |Δh| by the
larger of the two pooled bounds. Consequently M≤7R₀M/m, forcing M=0
when m>7R₀. See [RapidRow](lean/NetSlowCoreRapidRow.lean),
[RapidBound](lean/NetSlowCoreRapidBound.lean) and
[rapid_global](lean/NetSlowCoreRapidGlobal.lean). This coarse cutoff is
used only to reduce to a finite range of m. Take G=7R₀ above.

The proof leaves unrestricted effective transfer open. In particular,
the fixed-seven-rate result does not give a uniform cutoff under
independent variation of nucleotide or removal speeds as in 123.

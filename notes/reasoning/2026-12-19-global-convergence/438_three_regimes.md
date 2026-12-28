# Global asymptotic stability in three regulator-excess regimes

[three_regimes](lean/NetSlowCoreAbundantFisherGlobal.lean) proves
the union of [127](127_finite_abundance.md) and [173](173_finite.md)
with one uniform abundance threshold under the rate bounds and
initial conventions of [428](428_global_test.md). In particular, at
sufficiently high OmpR to EnvZ ratio, **total exit from the removal
complex at least as fast as nucleotide binding to free EnvZ**
($N+O≥B+C$) suffices whenever $A≤6F$, $C≤F$ or $F≤2D$.
The split between phosphate removal and release of unchanged OmpR-P
is unrestricted within the rate bounds. The proof gives no numerical
cutoff or experimental calibration.

For [434](434_exit_shift.md) let $a,y,h$ be the absolute scaled
ADP-bound sensor, free output multiplied by η, and removal complex,
and put $r=a'$, $D=-(a+h)'$. Set
$η=1/(N+O+m)$, $σ=1/(N+O+m+A/3)$ and $δ=η-σ$.
Replace the last term of the storage in [423](423_finite_entropy.md)
by $-ησr^2/(2a)$. The [new derivative](lean/NetSlowCoreAbundantFisherBinding.lean)
is the sum of $(a+σr)y'$, the nonnegative loss $σ(h+ay)(r/a)^2/2$ and
```
D log a + ησ(D'−Dr/(2a))r/a − δ(r²/a + Dr/a).
```
By the tangent inequality for temporal information, this last expression
dominates the [transfer derivative](437_filter_storage.md). Subtracting
the transfer storage and removing the equilibrium offset proves the
[positive amplitude sign](lean/NetSlowCoreAbundantFisherPositive.lean).
The propagated ADP-bound sensor floor ensures continuity on the hull.
At [zero amplitude](lean/NetSlowCoreAbundantFisherTangent.lean) the
same change in the quadratic derivative coefficient and the quadratic
transfer bound give the sign without dividing by the amplitude.
Thus ShorterSign holds. This discharges the last hypothesis for row 3.

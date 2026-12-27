# Total phosphorylated OmpR detects persistent motion

All the positive-growth detection results of [286](286_detection.md)
also hold for the total phosphorylated pool $P=y+h$, including OmpR-P
bound to ADP-EnvZ in the removal complex. Each readout may have
different constants. An assay pooling both forms need not resolve
the free fraction for this qualitative conclusion. Their concentrations
and equilibrium values can still differ. No sampling parameters or
experimental error levels are estimated.

## A common comparison for two opposite extrema

Suppose $P$ is constant on a compact invariant core. Set
$X=a+h$, $Z=X+z$, $W=Z+t$ and $S=m(E+P)>0$. The last two
equations in 286 hold with $a$ replaced by $X$ and this new source,
since $Jc=Oh+mP$. The first two become
$$ X'=BZ+Ah-(A+B+m)X,\qquad h'=k(P-h)(X-h)-Qh.$$
Here $Q=N+O+m$. Put $L=k(P-\min h)$ on the core.
At the maximum of $h$ use $k(P-h)\le L$ and $X-h\ge0$.
At its minimum the coefficient is exactly $L$. Thus both signed
maxima satisfy $(Q+L)\bar h\le L\bar X$. Use the elimination of
286 with $\rho=L/(Q+L)$ and $\alpha=B/(A+B+m-A\rho)$.
The denominator is positive since $\rho<1$. As before the negative
sign forces strict positivity of the final scalar coefficient, giving
zero range of all four variables. Then $P$, its balance and the two
totals fix the rest of the state.

[TotalBox](lean/TotalBox.lean), [TotalBounds](lean/TotalBounds.lean)
and [TotalOutput](lean/TotalOutput.lean) prove this comparison.
The common Observer argument now covers both outputs in
[FlatLimit](lean/FlatLimit.lean), [FlatSignal](lean/FlatSignal.lean),
[FlatRun](lean/FlatRun.lean) and [FlatGrid](lean/FlatGrid.lean).
In particular a limit of either readout or decay to zero of its
time derivative implies full convergence. For either output a
nonconvergent trajectory must show detectable changes in every
sufficiently late window at sufficiently fine regular sampling,
even with sufficiently small bounded measurement error.

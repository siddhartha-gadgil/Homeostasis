# A transverse obstruction visible in two complexes

At fixed positive rates and supplies, let M be the greatest failing
positive growth if a failure occurs. On each equilibrium-free minimal
compact invariant set S at M, the probability in [302](302_area_measure.md)
can be chosen with support projecting onto all of S. Write
P=y+h for pooled phosphorylated regulator (free and removal-bound),
C for the phosphotransfer complex and h for the removal complex.
For a variation w and velocity f write
$$
 R_i=f_P w_i-f_i w_P,\qquad D=R_C^2+R_h^2.
$$
Here P subscripts mean sums of the free and bound entries.
At some point of S the pooled velocity is nonzero. For every
nonnegative continuous state weight a positive at any such point,
the **same** probability satisfies
$$
                         \int a(x) D(x,w)\,d\nu>0.
$$
Thus a small region around one moving point suffices for detecting
variation beyond a mere timing change in the three concentration
readouts. This concerns linearized perturbations in the model. It
gives neither a numerical noise threshold nor a claim that both
complexes individually detect the effect.

## Why the support reaches every state

The [peak argument](lean/VariationPeak.lean) only needs phase
invariance over S. This permits [time-integrated tests](lean/VariationAreaTime.lean).
Integrating a continuous phase-invariant quadratic G along the
tangent flow for duration t produces a [window](lean/VariationAreaWindow.lean)
whose time derivative is the difference of the two endpoint
values. Hence its two endpoint averages [agree](lean/VariationAreaShift.lean)
without renormalizing the transported vectors. Take G to be squared
area norm times distance to the projection of the support.
The zero average persists, and [nonparallelism persists](lean/VariationAreaSupport.lean).
The compact projection is invariant in both directions, hence
[equals S](lean/VariationAreaBase.lean) by minimality.

## Chemical calculation

[VariationPool](lean/VariationPool.lean) uses the earlier pooled
constant-output theorem to exclude identically stationary P.
While its speed is nonzero, suppose the two minors vanish. Then
w and f are proportional on P,C,h with factor b=w_P/f_P.
Both satisfy the pooled variational row
$$
               u_P'=J u_C-O u_h-Mu_P.
$$
Consequently [b has zero derivative](lean/VariationTiming.lean).
The variation w−bf vanishes on C,h,y. In the h row the positive
product of removal association and free OmpR-P forces the ADP-bound
EnvZ entry to vanish. ADP binding and ATP dissociation successively
force free and ATP-bound EnvZ entries to vanish. The two totals
[finish the calculation](lean/VariationRead.lean), contradicting
transversality. Thus [D is positive arbitrarily near that time](lean/VariationReporter.lean).
Transporting a supported direction there proves the
[local integral assertion](lean/VariationLocal.lean).

## Consequence for convergence

[Transverse.full and global_of_readouts](lean/VariationAreaCover.lean)
allow either of two ways of applying [302](302_area_measure.md).
Require each derivative used to be nonnegative everywhere on the
section. Strictness, with the test allowed to depend on direction,
need cover only all directions at one state, or only D-positive
directions in a neighbourhood of one state where P is moving.
The latter follows using a continuous tent weight supported inside
that neighbourhood. Such a cover has yet to be constructed in general.

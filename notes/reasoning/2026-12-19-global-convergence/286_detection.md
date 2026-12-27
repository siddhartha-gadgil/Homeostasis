# Detecting persistent failure from a finite set of output samples

Fix any positive rates, growth and totals. Let $y$ denote **free**
OmpR-P and $p$ the positive equilibrium. There are a finite set
$T\subset[0,\infty)$ and $\epsilon>0$ such that for every trajectory
from a nonnegative initial state, at every sufficiently late $s$,
$$x(t)\to p\quad\Longleftrightarrow\quad
  |y(s+u)-y(s)|\le\epsilon\quad\text{for every }u\in T.$$
The offsets and tolerance work simultaneously for every starting
state. The starting time after which the equivalence holds may depend
on that state. It is also enough for the output derivative to tend to
zero, without assuming an output limit. Neither the times nor the
tolerance are estimated. This gives no practical sampling protocol,
no conclusion from early quiet observations, and no claim here for total
phosphorylated regulator until [287](287_total.md). The last section treats bounded readout error.

## Why free output cannot hide persistent motion

Here is an elementary alternative to the spectral argument of
[31](31_output.md) for the constant-output implication at positive
growth. It does not prove that note's stronger variance bound.

On a nonempty compact invariant core with constant output $y$ put
$Z=a+z$, $W=Z+t$ (here $t$ denotes the ATP complex), $L=ky$,
$Q=N+O+m$ and $S=m(E+y)>0$. Eliminate the transfer flux using
$y'=0$. The result is cooperative and affine:
$$
\begin{aligned}
a'&=BZ+(N+O)h-(A+B+L+m)a, &h'&=La-Qh,\\
Z'&=Ca+DW+Oh+S-(C+D+m)Z,&W'&=FZ+Oh+S-(F+m)W .
\end{aligned}
$$
Take maxima of all four variables multiplied by the same sign
$s=\pm1$. Write bars for these signed maxima. By evaluating at
each separate maximum,
$\bar h\le\rho\bar a$, $\bar a\le\alpha\bar Z$ where
$\rho=L/Q$, $\alpha=B/(A+B+m+m\rho)$.
Eliminating $\bar W$ gives
$$[(F+m)(C+D+m)-DF-((F+m)C+(F+m+D)O\rho)\alpha]\bar Z
  \le (F+m+D)sS.$$
With $s=-1$, $\bar Z\le0$ and the right side is strictly negative,
so the bracket is positive. Add the two inequalities. The range of
$Z$ vanishes, hence those of $a,h,W$ do too. The output equation
fixes the transfer complex and conservation fixes the other species.
See [FlatBox](lean/FlatBox.lean), [FlatBounds](lean/FlatBounds.lean)
and [FlatOutput](lean/FlatOutput.lean).

If the output converges, apply the result to the forward limit set.
If only its derivative tends to zero, every complete orbit on that
set has constant output. Each therefore converges to equilibrium,
so its constant output equals the equilibrium value. The whole set
then has constant output. See [FlatLimit](lean/FlatLimit.lean).

## Finite detection

On any compact set of nonnegative starts, each convergent orbit
enters a local attracting ball. This holds for all nearby starts by
continuous dependence. For every other orbit, some output sample
differs strictly from its initial value, again with a positive margin
for all nearby starts. A finite subcover gives common offsets and a
positive tolerance which detect every nonconverging start in the set.
All trajectories eventually enter the common box with each species
bounded by $E+R+2$ since both totals converge. Apply the detector
to every sufficiently late translate. Conversely convergence makes
all the sampled differences small. See [FlatRun](lean/FlatRun.lean).

On the minimal obstruction of [285](285_last.md), the stronger
conclusion holds that every sufficiently long time window sees
output both below and above two fixed, distinct levels. Use
[AreaVisits](lean/AreaVisits.lean) to cover the compact product of
the minimal set with itself by neighbourhoods of initial and target
points, each with a common finite hitting time. Apply this to two
points of different output in [FlatSignal](lean/FlatSignal.lean).
No periodicity assumption is involved.

## Regular sampling with bounded readout error

[FlatGrid.noisy_grid](lean/FlatGrid.lean) strengthens the conclusion
to one window length $L>0$, threshold $e>0$ and maximum step $h>0$.
For each trajectory and every sufficiently late $s$, take any
$0<\delta\le h$ and sample at $s+n\delta$ for the nonnegative
integers with $n\delta\le L$. If the readings $v_n$ differ from
the true free output by at most $e/4$ each, then
$$x(t)\to p\quad\Longleftrightarrow\quad
  |v_n-v_0|\le e\quad\text{for all those indices}.$$
The late-time threshold is independent of the grid and errors.
This concerns observation error only, with the dynamics unchanged.

Indeed $|y'|$ has a common finite upper bound $C\ge1$ once inside
the eventual box. Cover the finite offsets above by $[0,L]$.
For $\delta\le\epsilon/(2C)$ use the preceding grid point for
each offset. If the trajectory does not converge, some true sampled
difference exceeds $\epsilon/2$ by the mean value theorem. Put
$e=\epsilon/4$. Observation errors change differences by at most
$e/2$, whereas convergence eventually puts all true differences
below $e/2$. The common error allowance is existential.

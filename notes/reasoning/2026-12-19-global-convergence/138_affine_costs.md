# All growth rates by a norm depending on equilibrium output

**Theorem.** In [137](137_fixed_capture.md) the upper bound on m
can be dropped, possibly decreasing the rate neighbourhood.
Thus, with $F=1$ and $(A,B,C,D,J,N,O)$ sufficiently close to
$(2,10,1,5,1/2,1,1)$, convergence holds at every growth rate,
for all $E,R,b,k,I>0$ with the closed convention of
[04](04_execution_trace.md). At the exact centre and $m>0$ on
the prescribed totals, some norm of the error from equilibrium
decays at least as fast as $\exp(-mt)$.

A slow growth assumption would require timing data in addition
to abundance and kinetic measurements. This removes that assumption
in the indicated region while allowing scarcity of either protein,
independent association rates and arbitrary dissociation of the
transfer complex. The neighbourhood size is qualitative.

## Keeping one parameter fixed

In the notation of 137 take $g=br_*$ and $L=ky_*$.
The slow and rapid capture tests of [135](135_nucleotide_weights.md),
with the strict comparisons in 137, work for $g\le1/15$ or
$g\ge13/10$ at all growth rates. We only need the intervening
interval. At the centre $0<L\le L_0=1/15$ by 129.
The [switching obstruction](136_capture_gap.md) prevents using
a single norm for every L. Instead we use the idea of
[affine parameter-dependent Lyapunov functions](https://epubs.siam.org/doi/10.1137/060668948)
on the **costs of directions**. The norm itself need not be affine.
The parameter
\[
                         s=1-15L\in[0,1]
\]
belongs to the equilibrium and is constant throughout a trajectory.
In particular its time derivative contributes nothing.

Use the signed directions $v_i$ of 137 plus $e_r,e_c$ in the
same scaling. For each of the intervals
\[
             [4,21]/60,\quad[21,48]/60,\quad[48,78]/60
\]
of g use a separate list of slopes $d_i$ with $|d_i|\le1/2$.
The cost of either sign is $b_i(s)=1+s d_i$. Take the convex
hull of both signs of $v_i/b_i(s)$ as unit ball. These balls
are uniformly equivalent since the underlying finite spanning
list is fixed and all costs lie in $[1/2,3/2]$.

## Interpolating decompositions

Let $M(s)$ be M of 137 with the coefficient $1/15$ in the
binding flux replaced by $(1-s)/15$. It suffices to preserve
the ball under the three resets of (1) there and
\[
             T(s,g)=\mathrm{Id}+(M(s)+gP)/40 .
\]
Check both endpoints of each g interval and interpolate by
convexity at fixed s. A reset image of a direction has a fixed
nonnegative representation using signed directions. It suffices
that its cost fits at $s=0,1$ by affinity.

For a fixed endpoint g take nonnegative representations of
$T(j,g)v_i$ for $j=0,1$. Write $C_{jl}$ for the cost of
representation j using the prices at $s=l$. Check
\[
 C_{00}\le b_i(0),\quad C_{11}\le b_i(1),\qquad
 C_{01}+C_{10}\le b_i(0)+b_i(1).
\]
The mixture of the two representations with weights $1-s,s$
gives exactly $T(s,g)v_i$. Its cost is
\[
 (1-s)^2 C_{00}+s(1-s)(C_{01}+C_{10})+s^2 C_{11}
 \le b_i(s).
\]
The [checker](computations/verify_capture_affine.py) uses
[the slopes and supports](computations/capture_affine.json)
and the [directions from 137](computations/capture137.json).
Run it with python-flint and assertions enabled. It reconstructs
all 3633 representations by rational linear algebra, checking
the six coordinates, coefficient signs and price bounds. The
directions have common scaling
$184770082751410165548000\cdot3600^{93}$, used also on the
two new axes. For discovery we slightly discounted those axes
when finding representations, then solved linear inequalities
for the slopes. Slopes of either sign are essential to this search.

## From the certificate to convergence

At the centre the exact secant drift without dilution is
\[
        M(s)+gP+b\hat p Q+IU+k\hat a H
\]
with hats denoting actual concentrations. A small Euler step is
a convex combination of the identity and the four certified maps.
Hence the upper norm derivative is at most minus m times the
norm for the full error on prescribed totals. This proves the
asserted estimate, and applying it from the past on the omega
set handles arbitrary initial totals for positive m. The closed
case is already covered by 137.

For nearby rates let $\eta$ bound the maximum distance to the
centre and use $s=1-L/L_0$ with the **current** $L_0$ of 129.
The estimate $L\le L_0$ still holds by $J<A$ and $CF<BO$.
Compare the drift to the certified one at this s and the same g.
All potentially unbounded terms involving $b\hat p,I,k\hat a$
are identical. The remaining matrix difference has operator norm
at most $C\eta$ uniformly by smooth dependence of $L_0$ and
uniform equivalence of the norms. Thus at $m>C\eta$ the same
argument gives exponential decay with exponent $m-C\eta$.
For the rest choose $\eta$ sufficiently small so that both
$\eta$ and $C\eta$ are within the slow-growth bound of 137.
This proves the theorem.

## Formal coverage at the centre

[AffineGlobal.all_speeds](lean/AffineGlobal.lean) proves global asymptotic
stability in the positive equilibrium regime at the exact centre, for
all positive totals and independent positive b, I and k. On the
prescribed totals the proof gives exponential decay in the gauge at
positive growth. At zero growth the positive equilibrium statement
assumes $R>Y$ and uses the admissibility convention above.
The extension to an open neighbourhood is a separate argument.

Run `bash lean/check_chemical.sh --affine` from this directory after
building the Lean library. The [generator](computations/emit_capture.py)
uses Python standard-library rational arithmetic. Its output is checked
by Lean in a temporary directory. Neither the linear solves nor the
external rank checks enter the trusted proof. The checker verifies
spanning by explicit axis decompositions, the price comparisons,
and the signed coordinate identities for all 3,633 representations.
[AffineCheck](lean/AffineCheck.lean) proves the interpolation inequality,
[AffineOperators](lean/AffineOperators.lean) identifies the operators
in the coordinates $w=c+r,c$, and [AffineMiddle](lean/AffineMiddle.lean)
joins the three intervals to the two outer ranges of 135.

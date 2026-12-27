# Uniform convergence with no upper bound on catalytic transfer

**Theorem.** Normalize $F=1$. For some $\epsilon>0$, if
\[
 \max_{G\in\{A,B,C,D,N,O\}}|G-1|\le\epsilon,\qquad
                         J\ge1-\epsilon ,
\]
there is global convergence for all $I,b,k,E,R>0$ and $m\ge0$.
Use the closed convention of [04](04_execution_trace.md).
At the exact centre $A=B=C=D=N=O=1$, for $J\ge1$ and positive
growth on prescribed totals, some norm of the error decays at
least as fast as $\exp(-(m-2(L-1)_+)t)$, $L=ky_*$.

In this region the complex that transfers phosphate can release
product arbitrarily rapidly. Binding itself can still be slow and
the competing dissociation can be faster or slower than delivery.
The conclusion does not require a bound on any of those ratios
or on the abundance of either protein. The neighbourhood of the
other first-order rates remains qualitative.

## Splitting the remaining generator

Use [140](140_rapid_delivery.md) with $g=br_*$. Work first at
the centre and allow $I=0$ as well. The first test of 140 covers
$I\ge(g-1)(J-1)$, so we need only
\[
                 g>1,\qquad 0\le I\le(g-1)(J-1).
\]
Use the same capped output coefficient $l=\min(L,1)$ and the
same generators as in 140. Set $T_{J,l}=M_{J,l}+P$.

For $1\le J\le2$, $L\le1$ by the bound of 140 since
$(2+m)(1+m)\ge J$. Also $I\le g-1$. Therefore it suffices to
check the resets for H,Q,P and $(P+U)/2$, and short Euler steps
for $T_{J,l}$. Indeed $(g-1)P+IU=(g-1-I)P+I(P+U)$.
The [checker](computations/verify_delivery_middle.py) uses the
[lower interval](computations/delivery_lower.json) $[1,3/2]$
and [upper interval](computations/delivery_upper.json) $[3/2,2]$.
It verifies 1335 and 1400 distinct nonzero images on 222 and 235
opposite pairs respectively. The generator steps have length
$1/50$ and are checked at the endpoints of J and l.

For $J\ge2$ put $\delta=1/J$. The remaining transfer terms
are nonnegative combinations of P and
\[
                      G_\delta=\delta P+(1-\delta)U ,
\]
since $I/(J-1)\le g-1$. We construct a ball preserved by the
resets for $H,Q,P,G_\delta$ and sufficiently short Euler steps
for $T_{J,l}$ and $D_1$ of 140. The ball varies with J.

## A box and four extra directions

In coordinates $(a,z,t,h,c,r)$ define
\[
 d=a-t,\quad x=z+2(a+h),\quad Y=x+c,\quad W=x-d/2+c+r.
\]
Use the signed hull of the 390 pairs in the
[data](computations/moving_capture.json) and four additional pairs.
In all geometric descriptions divide the integer directions by the
common scaling in the data. The fixed list spans the space,
has $|W|\le1$, and its directions on $W=1$ are exactly the
corners of
\[
 0\le a\le2/5,\quad 0\le h,d\le1/5,\quad
 0\le x\le1+d/2,\quad d/2\le Y\le1+d/2.                    \tag{1}
\]
The four extra directions, with their negatives understood, are
\[
 W=1,\quad x=0,\quad d=1/5,\quad Y=\delta d,\qquad
            a\in\{0,2/5\},\quad h\in\{0,1/5\}.             \tag{2}
\]
Thus on $x=0$ the ball includes all of (1) down to $Y=\delta d$
by interpolation in $a,h,d,Y$.

For fixed directions the [checker](computations/verify_moving_capture.py)
checks the resets for H,Q,P,Z, plus U away from $|W|=1$.
It checks steps of length $1/100$ for $T_{2,l}$ at $l=0,1$
and for $D_1$. There are 2126 distinct nonzero images.
At each such direction $T_{J,l}=T_{2,l}+(J-2)Z$ therefore
admits a sufficiently short step by convexity.

Away from the face pair the $G_\delta$ reset follows by convexity.
On the face, Q resets Y to $1+d/2$, P to $h+d$, and
$G_\delta$ to
\[
                        (1-\delta)x+\delta(h+d).
\]
These resets change only Y in the displayed coordinates.
For $x=0$ all three land in the enlarged interval. For the
other corners $x=1+d/2$, all three land between $d/2$ and
$1+d/2$ by $\delta\le1/2$. This works on (2) as well.

## Checking the moving directions

Only H and the two drift generators remain on (2). For H the
image at $\delta=1/2$ already occurs among the fixed checks.
The checker verifies its image at zero in the fixed hull as
well, so affinity suffices.

For $T_{J,1}$ on (2), $Jc=d$ and
\[
 W'=x'=0,\qquad a'=-4a,\quad h'=a-2h,\quad
 d'=2h-2d,\qquad Y'=h-\delta d .
\]
The derivatives of a,h,d point into their intervals at endpoints.
The lower slack derivative $Y'-\delta d'=(1-2\delta)h+\delta d$
is nonnegative and the upper slack is strict. Thus a short
Euler step fits on $x=0$. When $a=0$, $T_{J,0}$ has the
same action there.

At the other two moving directions check the $T_{J,0}$ step
of length $1/100$ by paired endpoint representations. Check
$D_1$ the same way on all four. Specifically, for every direction
v form the concatenation $(v(1/2),v(0))$, including fixed
directions with identical entries. The target is the analogous
pair of stepped vectors. Even at the limiting endpoint zero
the step is defined by $Jc=d$ on (2). The checker verifies a
single nonnegative representation of this pair with weight sum
at most one. Both the targets and the directions depend affinely
on $\delta$, so the same weights work throughout. These six
paired tests and four H tests complete the moving checks.
Both scripts require python-flint and assertions enabled.

Since the lists are finite, short steps fit at all directions
simultaneously for each fixed parameter choice. The arguments
of 140 now prove the stated exponential estimate and convergence
at the centre. They also exclude nonzero bounded whole-line
solutions of the equilibrium linearization above the closed
threshold: apply the same face maximum argument on the compact
orbit closure at zero growth, or exponential decay at positive
growth. All these arguments allow $I=0$, with the boundary
observations of [111](111_slow_growth.md).

## Uniform neighbourhood

Otherwise take failures with $E=F=1$, the six ratios tending to
one and $J\ge1-o(1)$. By [110](110_fast_complex.md) take a
convergent subsequence of all remaining parameters with limiting
$J\ge1$, positive b,k,R and nonnegative I,m. At limiting zero
growth the argument of 111 applies verbatim: at and below the
closed threshold use its boundary splitting, and above threshold
use the shifted bound of 06, interior whole-line convergence
and the linearized conclusion just proved. The boundary cycle
in 111 remains irreducible for any positive J.

At positive limiting growth, limits of equilibria are interior
by the two sources and the production terms as in 04, also when
$I=0$. The centre estimate around such an equilibrium forces
every complete trajectory on the limiting totals to equal it,
by translating the estimate from the past. Thus all the offending
omega sets shrink to that equilibrium by compactness of translated
trajectories. Dividing the errors by their positive maxima on
those sets and extracting normalized trajectories through maxima
as in 111 gives a nonzero bounded whole-line solution of the
limiting linearization. This is impossible, proving uniformity.

## Lean coverage

[MovingGlobal.every_transfer](lean/MovingGlobal.lean) proves the full
centre result with positive dissociation and $J\ge1$. In particular
there is no upper bound on J or on the ratio of dissociation to
catalytic delivery. The positive equilibrium theorem covers all
positive totals at positive growth and $R>Y$ at zero growth with
the admissibility convention of 04. The neighbourhood extension and
the limiting case $I=0$ remain separate from this theorem.

Run `bash lean/check_chemical.sh --affine` after the library build.
The [generator](computations/emit_moving.py) uses exact rational solves
and emits Lean witnesses at both endpoints of $s=2/J$. There are 390
fixed directions and four moving directions up to sign. Each image
is bounded between two points of the hull agreeing in all coordinates
except c. On the face this uses products of interval weights for
the three coordinates a, h and d. The [interpolation proof](lean/MovingBounds.lean)
checks cancellation of the quadratic term when both coefficients and
directions move. [MovingStep](lean/MovingStep.lean) relates the checked
images to the error generator. [MovingSafe](lean/MovingSafe.lean)
gives a common step of length $1/(100+J-2)$ for each of the two
transfer drifts at fixed J. In total Lean checks 3,148 image bounds,
including repetitions and zero images.

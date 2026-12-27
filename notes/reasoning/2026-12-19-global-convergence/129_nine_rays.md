# Nine rays for convergence at every protein abundance

**Theorem.** Use the [physical rates](04_execution_trace.md).
Write $K=N+O$. The following conditions suffice for global
convergence at every growth rate and all $E,R,b,k>0$:
\[
 \begin{gathered}
 B\ge4K,\quad D\ge5K/2,\quad C\le K/2,\quad F\le4O,\quad A\le B,\\
 I\ge\max(F,O),\qquad J\le\min(A,O,K/2).
 \end{gathered}                                                 \tag{1}
\]
Use the closed boundary convention of 04. For positive dilution m
on the prescribed totals, a norm of the error from equilibrium
decays at least as fast as $\exp(-mt)$.

This permits independent variation of all first-order rates.
In particular the binding of ADP to free EnvZ and dissociation of
ATP from EnvZ may each be fast compared with exit from the
OmpR-P complex. There is no upper bound on either speed or on
dissociation from the transfer complex. With $N=O$ the two catalytic
steps J and O can be equally fast. These are conditional comparisons
of rates, with no calibration of the nucleotide concentrations.
Unlike [128](128_abundance_box.md), the test applies even at a
shortage of unphosphorylated regulator. It uses the face argument
of [58](58_polytope.md) with a new ball whose invariance can be
verified by hand.

## A more flexible test

Put
\[
 \alpha=CF/(B(D+F)),\quad \beta=O/K,\quad \theta=D/(D+F),
 \qquad L_0=A\alpha/\beta .
\]
It suffices more generally to have
\[
 \begin{gathered}
 J\le\min(A,D,O,K/2),\quad I\ge\max(F,O),\quad CF\le BO,\\
 0<d<1,\quad Fd\le O,\quad B(1-d)\ge K,\quad
 D+F-K\ge(1-d)\max(C/d,L_0),\\
 \gamma,\sigma>0,\quad \gamma+\sigma<1,\quad B\gamma\le K,\quad
 2(\gamma+\theta\sigma)\le\beta,\\
 (B+C+J-K)\gamma\ge J+(D-J)\sigma,\qquad
 (D+F-K)\sigma\ge C\gamma .
 \end{gathered}                                                \tag{2}
\]
Indeed under (1) take
\[
 d=1/4,\qquad \gamma=J/(B-4K/3),\qquad
 \sigma=C\gamma/(D+F-K).
\]
Then $L_0\le CF/((D+F)\beta)\le4K/5$,
$\gamma\le3\beta/8$, $B\gamma\le3J/2\le3K/4$ and
$\sigma\le\gamma/3$. For the penultimate test use
\[
 (D-J)\sigma-C\gamma=(K-F-J)\sigma\le K\gamma/3 .
\]
The other conditions follow directly.

## Error equation

When a positive equilibrium exists, $L=ky_*$ satisfies
$0<L\le L_0$. In fact the sufficient comparison in
[59](59_open_polytope.md) follows from $J\le A$ and
\[
 (D+F+m)(O+m)-(D+F)O(1+m/K)
       =m(O+(D+F)(1-\beta)+m)\ge m CF/B .
\]
Use the deviations of [58](58_polytope.md), in order $a,z,t,h,c,r$.
Introduce $w=c+r$, $p=-a-z-t-h-c$, $y=-h-w$.
On the prescribed class the error generator is
\[
 M_L+b r^{\rm abs}P+b p_*Q+k a^{\rm abs}H-m\,\mathrm{Id}
\]
where superscript abs denotes actual concentration.
The three maps identity plus P,Q,H respectively perform
\[
 c\gets-a-z-t-h,\qquad c\gets w,\qquad
 (a,h)\gets(a+h+w,-w)
\]
in coordinates $(a,z,t,h,w;c)$ with all unlisted coordinates
unchanged. The base generator in these coordinates is
\[
 M_L x=
 \begin{pmatrix}
 Bz-(A+L)a+Kh\\
 Aa+Dt+Jc-(B+C)z\\
 Cz-(D+F)t\\
 La-Kh\\
 Oh-Jc\\
 -(I+J)c
 \end{pmatrix}.
\]
The functional
\[
 W=(1+\alpha)a+z+\theta t+(1+\alpha+\beta)h+w
\]
satisfies $WM_L x=\beta(L-L_0)a$.

## The ball and the three binding steps

Use five base rays in $(a,z,t,h,w)$ coordinates,
\[
 e_a,\quad e_z,\quad e_t,\quad
 u=e_h-\gamma e_z-\sigma e_t,\quad e_w ,
\]
with cost equal to their strictly positive W value. Add four rays
of cost one, the corners of the trapezoid
\[
      h=-1,\quad w=1,\quad a+z+t=1,\quad
                  a,z\ge0,\quad 0\le t\le d .                \tag{3}
\]
Lift every ray to the two endpoints of
\[
                   -a-z-t-h\le c\le w.                       \tag{4}
\]
Divide each lifted vector by its cost and take the convex hull
of both signs. These 18 pairs span six dimensions, giving a norm
ball. Each nonnegative combination of rays may be lifted anywhere
in its interval (4) at the sum of the costs, since the intervals
add. This permits independent endpoint checks below.

Both c replacements preserve the ball. The H step fixes (3)
and the first three base rays, and sends $e_w$ to the corner
$a=1$ of (3). It sends u to $e_a-\gamma e_z-\sigma e_t$
at unchanged c. This signed sum can realize both required lifts
by choosing all c coordinates zero or all at the lower endpoint.
Its cost $1+\alpha+\gamma+\theta\sigma$ is at most $Wu$ by (2).

## Inward steps at the five base rays

For every lifted generator x we show that $x+\epsilon M_Lx$
costs at most the cost of x for all sufficiently small positive
$\epsilon$. It suffices to test the two endpoints of L by convexity.
On the base cone use coefficients
\[
                 a,\quad z+\gamma h,\quad t+\sigma h,\quad h,\quad w .
\]
At any of the five rays each zero coefficient must have
nonnegative derivative. At $e_a,e_z,e_t,e_w$ this follows
directly using (4), $J\le A,D$ and $L\ge0$. For instance at
$e_t$ the z derivative is at least $D-J$. At u the first
three derivatives are bounded below by
\[
 K-B\gamma,\quad
 (B+C+J-K)\gamma-(D-J)\sigma-J,\quad (D+F-K)\sigma-C\gamma
\]
and $w'\ge O$. The lifts remain feasible. At $c=w$ one has
$r'=Oh+Ic\ge0$. At $p=0$ one has $p'=Ft+Ic\le0$ since
$c=-a-z-t-h$ and $I\ge F$ (at u both t and c are negative).
Thus the step is a nonnegative combination of lifted base rays.
Its cost is its W value, which cannot increase since $a\ge0$.

## Inward steps at the four additional rays

Start at a corner of (3) with $c=0$ or 1. Define
\[
          l=K+La,\qquad q=Jc-Ft,\qquad j=N+La-Jc .
\]
From the stepped vector subtract
$\epsilon(q e_z+j e_w)$ in the five displayed coordinates.
The remainder has $-h=w=a+z+t=1-\epsilon l$. It lies in
$(1-\epsilon l)$ times the trapezoid. Indeed at $a=0$
the a derivative is $B(1-t)-K\ge0$. At $z=0$ the corrected
z derivative is $Aa+(D+F)t\ge0$. At $t=0$ the t derivative
is nonnegative. At $t=d$ we need
\[
                  Cz+dLa\le d(D+F-K)
\]
which follows from $a+z=1-d$ and (2).

For $c=0$ take all lifts with c zero, which realizes the required
new c exactly. For $c=1$ take $c=0$ on $e_z$ and $c=1$ on
$e_w$ before multiplying by the signed coefficients. The remainder
can have any c between zero and $1-\epsilon l$. The required
value $1-\epsilon(I+J+j)$ lies there for small $\epsilon$ since
$I+J+j-l=I-O\ge0$.

Finally $|q|+|j|\le l$. At $c=0$ this is $Ft\le O$.
At $c=1$ it suffices that
\[
                   \max(J,O-J)+|N-J|\le K.
\]
For $J\le N$ use $\max(J,O-J)\le O$. For $J>N$ use
$2J\le K$ and $O\le K$. Thus the remainder plus the two
signed contributions has cost at most one.

## Convergence

The finite steps just proved give nonpositive upper norm derivative
for the undiluted part by the supporting functional argument in 58.
The scalar dilution term gives the exponential estimate and, by
applying it from the past on the omega set, convergence also for
initial totals off the prescribed class.

For $m=0$ use 04 at and below threshold. Above threshold, at a
positive maximum of the error norm on an interior compact omega
set, freeze the generator T. A small step identity plus
$\epsilon T$ preserves the ball. By the supporting-functional argument of
[58](58_polytope.md), this gives a nonzero vector killed by T. But $L=L_0$ and
$WT x=\beta k a^{\rm abs}y$ force $y=0$ on the kernel.
Then $Kh=L_0a$, $Bz=Aa$, $(D+F)t=Cz$, $Jc=Oh$.
If a is nonzero, both $r=-h-c$ and $p=-a-z-t-h-c$ have
opposite sign to c, contradicting
$b r^{\rm abs}p+b p_*r=(I+J)c$. If a vanishes every coordinate
does. This completes the proof.

## Lean verification of the rate and step inequalities

After building LeanTheory, run [check_nine.sh](lean/check_nine.sh).
[Order.test](lean/NineRates.lean) derives (2) from (1).
[Capture](lean/NineCapture.lean) bounds the equilibrium coefficient
directly from the eight velocities. It uses only positivity, nonnegative
growth, $J\le A$ and $CF\le BO$.

[Test.cone](lean/NineCone.lean) gives a uniform Euler step on the whole
lifted base cone. For example $Z=z+\gamma h$ satisfies
$Z'\ge -(B+C+J)Z$ by (2) and the lower lift inequality. Thus
$\epsilon(B+C+J)\le1$ suffices for that coordinate even near its zero set.

[Test.trap](lean/NineCorner.lean) works throughout the trapezoid,
including every intermediate lift $0\le c\le1$. Use lift zero on
$e_z$ and lift $c$ on $e_w$. The remaining complex coordinate becomes
$c[1-\epsilon(I+J+j)]$. Its upper bound follows from
$I+J+j-l=I-O+J(1-c)\ge0$. For the top edge put $M=\max(C,dL)$.
Then
\[
 Cz+dLa\le M(1-t)\le d(D+F-K)+(C+dL)(d-t).
\]
Consequently $\epsilon(C+dL+D+F)\le1$ protects the upper edge
even when the starting point is strictly below it.

## Formal assembly and convergence

[The combined theorem](lean/NineOrder.lean) takes the physical rates
and inequalities (1) directly. It covers arbitrary nonnegative initial
states at positive growth and the closed classification with prescribed
totals. Both positive-equilibrium cases include Lyapunov stability and
uniform attraction on compact sets of admissible starts.

[The ball](lean/NineBody.lean) is defined by the closed symmetric convex
hull of the entire base cone cut off at unit cost together with the lifted
trapezoid. Tau Ceti's closed convex hull bound gives compactness in finite
dimension. A strictly feasible point and its negative give a neighbourhood
of zero. [Gauge bounds](lean/NineGauge.lean) and [the lift](lean/NineLift.lean)
control the output binding update by splitting c into its positive and
negative parts. [The signed correction](lean/NineStep.lean) and
[the three projections](lean/NineProject.lean) use this same ball.
[The base step](lean/NineBase.lean) uses one step size for all its points.

[The secant](lean/NineSecant.lean) is the exact difference of the two
mass-action velocities in the six chosen coordinates after removing
dilution. [The positive-growth proof](lean/NineGlobal.lean) also gives the
exponential error estimate on prescribed totals. At zero growth above
threshold, [injectivity](lean/NineKernel.lean) and [existence of the
equilibrium](lean/NineEquilibrium.lean) give [global stability](lean/NineClosed.lean)
by the general [supporting-functional theorem](lean/ConvexFlow.lean).

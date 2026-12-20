# Small sensor abundance with unrestricted transfer kinetics

Fix compact positive ranges for the seven first-order rates
$A,B,C,D,F,N,O$ in the [physical notation](04_execution_trace.md).
There is a common $\epsilon>0$ such that
\[
                              k E<\epsilon
\]
implies global convergence for **every** $b,I,J,R>0$ and $m\ge0$.
Here E and R are total sensor and regulator. Use arbitrary nonnegative
starts at positive growth, and prescribed totals and the closed
classification at zero, with only the stationary boundary exception
above threshold. Equivalently a sufficiently slow association of free
OmpR-P to ADP-bound EnvZ works at fixed enzyme abundance, even when
the regulator total and all three rates of phosphotransfer vary freely.

The [small-enzyme contraction](04_execution_trace.md) required bounds
on the transfer kinetics and on R. Here we freeze just the output-side
binding derivatives over finite intervals and leave the other binding
derivatives arbitrary. A change to cumulative flux coordinates gives
a system of copying equations. Its determinant changes sign precisely
at the closed set point. At the singular value one must retain a
constant input and quotient out a common translation.

## The variational system to be frozen

Scale concentrations by k and replace b by $b/k$ so $k=1$. Along a
putative sequence of failures $E\to0$, [69](69_slow_area.md)
allows us to assume $J\ge J_0>0$. Use the compact interior support
from [36](36_transverse.md) with fixed totals. A uniform exponential area bound
on this support is impossible.
At every duration some transverse variation has final length at
least its initial length, by the nonnegative invariant mean.
Wedging with the velocity, bounded above and away from zero on the
support for each fixed parameter choice, rules out exponential
decay of all areas there.

Use perturbations X of $(a,z,t,h)$, U of $y+h$, and C of the transfer
complex c as in 69. In the equations below C as a perturbation is
written $C_1$ to distinguish the rate C. Remove dilution by multiplying
variations by $e^{mt}$. Put $g=br,\ v=bp$ along the base trajectory.
The resulting system is
\[
 \begin{aligned}
 X'&=L(y)X+e_z JC_1+a(e_h-e_a)(U-X_h),\\
 U'&=JC_1-OX_h,\\
 C_1'&=-g(\mathbf1^\top X+C_1)-v(U+C_1)-(I+J)C_1,\\
 L(Y)&=\begin{pmatrix}
 -A-Y&B&0&N+O\\
 A&-B-C&D&0\\
 0&C&-D-F&0\\
 Y&0&0&-N-O
 \end{pmatrix}.
 \end{aligned}                                                   \tag{1}
\]
Here and below a,y in coefficients are actual concentrations.

Write
\[
 s=\frac{ACF(N+O)}{B(D+F)O}.
\]
On the support $0\le y\le s+K E$ by the [shifted weight](06_logarithm.md).
Moreover for $P=y+h+p+c$ one has $P'=Ft-Oh-mP$. Hence $mP\le FE$
by taking a maximum on the support, including trivially when $m=0$.
Thus
\[
            |y(t)-y(t_0)|\le K E(1+|t-t_0|) .                   \tag{2}
\]
This estimate uses no derivative bound on the complex c.

## Frozen area lemma

Fix the seven rates and $0\le Y\le s$. In (1) replace y by Y and
a by zero. The propagator on the exterior square then decays
exponentially, uniformly over arbitrary continuous nonnegative
$g,v,I$ and $J\ge J_0$. The rates may depend on time and need
only be bounded on each compact interval. Constants can depend on
the frozen values and $J_0$.

To prove this use four variables w, two cumulative variables Q,H
and one constant D (written $D_0$ below). Set
\[
 X=L(Y)w+e_z Q,\quad U=Q-Ow_h+D_0,\quad C_1=H-Q .
\]
The lifted equations are
\[
 w'=L(Y)w+e_z Q,\qquad Q'=J(H-Q),\qquad D_0'=0,
\]
\[
 H'=g(Fw_t-H)+v(Ow_h-D_0-H)+I(Q-H).                           \tag{3}
\]
Indeed $\mathbf1^\top X=Q-Fw_t$, and differentiation gives (1)
with frozen coefficients. The transient matrix $L=L(Y)$ is invertible
by the exit through t. Put
\[
 d=-L^{-1}e_z=
 \left(\frac{B(D+F)}{ACF},\frac{D+F}{CF},\frac1F,\frac{Y}{Os}\right)^\top .
\]
The kernel of the map to $(X,U,C_1)$ is exactly the span of
$(d,1,1,Y/s-1)$ in $(w,Q,H,D_0)$ order. In particular for $Y<s$
we can and will put $D_0=0$. These relations are checked
[symbolically](computations/verify_frozen_copy.py).

### Copying and a uniform event

First take $0<Y\le s$ and $D_0=0$. Scale the four w coordinates to
$w_i/d_i$. Call these rows the core. Each core equation is a sum of
positive multiples of source minus recipient, using $Ld+e_z=0$.
In particular there are edges
\[
           Q\to z,\quad z\to a,\quad z\to t,\quad a\to h
\]
in scaled row labels. The core rates are fixed. Q copies H at
rate J. H copies Q, the t row, or the h row at rates $I,g,v$,
respectively, with the h row multiplied by $Y/s$ when read.
All copy multipliers belong to $[0,1]$.

As in [63](63_copy.md), use independent inhomogeneous Poisson clocks
for each assignment, recording the source label even for a scaled
copy. The expectation of the product of copy matrices gives the
linear propagator. Each update differs from identity by rank at
most one, so the same representation on pair determinants gives
the actual exterior-square propagator. Every update is nonexpansive
in the maximum absolute pair determinant. A product whose source
labels all agree has rank at most one, even with scaling, so it
kills every area.

Here is a uniform positive probability event giving this rank
bound. Use four consecutive intervals of length one.

1. In the first, prescribe only the core updates copying z down the
   displayed tree, in the indicated order, excluding $Q\to z$.
   At its end all core labels agree.
2. Freeze the core in the second interval. Require at least one
   $Q\gets H$ in each of the second and fourth intervals. This
   requirement costs a probability factor at least
   $(1-e^{-J_0})^2$. At the end of the second interval, either
   Q and H agree, or Q has one label and H the common core label.
   Indeed after the first $Q\gets H$ the only other source for
   the pair is the core.
3. Condition on the entire schedule of clocks updating Q,H, which
   is independent of the core clocks. In a trial schedule keep the
   core frozen through intervals three and four. Mark the common
   core label and follow that mark through Q,H. If Q ever has the
   mark from the end of interval two onwards, both pair rows have
   it at that time, so freezing the core succeeds.
4. Otherwise prescribe $z\gets Q$ followed by the same downward
   tree in interval three, with no other core events, and keep
   the core frozen in interval four. Q keeps its label throughout
   intervals three and four. To see this, any ancestry of Q going
   through a core read in those intervals would have acquired the
   mark in the trial schedule. Thus all core rows have Q's label
   after interval three. At the first $Q\gets H$ of interval four
   H must have this same label, and agreement persists.

Each prescribed core schedule has a fixed positive probability,
for instance by placing ordered events in disjoint subintervals.
The smaller of these probabilities, including the common initial
prescriptions, gives a uniform lower bound conditional on the
required pair events. Thus over four time units the exterior square
contracts by a uniform factor below one. Iteration proves the
lemma for $0<Y<s$. At $Y=s$ the unscaled copying rule also gives
exponential contraction of diameter on the six rows modulo
translations by the same event.

### The singular value and the zero endpoint

At $Y=s$ the six physical coordinates identify with the quotient
of the six copying rows by translations, together with $D_0$.
The quotient map for $D_0=0$ is exponentially contracting.
The input from $D_0$ to this quotient over each unit interval
is uniformly bounded despite the factor v in (3). Indeed start all
six rows at zero. Each $H\gets h$ subtracts $D_0$ from the copied
value. A single backward ancestry encountering this assignment
must return from the core to the pair via $z\gets Q$ before it
can encounter another such assignment. Thus the absolute value
at any row is at most $|D_0|$ times one plus the count of
$z\gets Q$ events, whose expectation is bounded. The same bound
holds on subintervals of length one. In the resulting block
triangular system the constant component is scalar, so the two
diagonal blocks on areas are the exterior square of the contracting
quotient and the quotient itself. Both decay exponentially, and
the off-diagonal unit steps are uniformly bounded. Iterating the
triangular system gives exponential area decay, absorbing any
linear factor by decreasing the exponent.

At $Y=0$ take $D_0=0$. Now $w_h'=-(N+O)w_h$ is autonomous.
On the other five rows with $w_h=0$ use the same scaling and
copying argument, omitting h from the core tree. The v event
resets H to zero and can be assigned the current z label with
multiplier zero. This gives bounded propagators and exponentially
decaying areas for the five rows. Input from $w_h$ over a unit
interval is uniformly bounded. The forcing of the a row has a
fixed coefficient. The v event sets H to $Ow_h$, so it cannot
raise the maximum absolute row value above the larger of the
previous maximum and $O\sup |w_h|$. Equivalently apply scalar
comparison with this latter bound plus the integrated absolute
forcing of the a row. The diagonal area blocks now consist of
the five-row area map and the bounded five-row map multiplied by
$e^{-(N+O)t}$. The same triangular argument proves the lemma.

## From the frozen family to the nonlinear flow

For each fixed frozen tuple the lemma gives a duration T with
area norm at most $1/4$ in the **physical** Euclidean coordinates
of (1), uniformly in all four remaining coefficients. There is
also a common finite bound for the area norm on every shorter
interval. Both facts hold on intervals with arbitrary initial
time. In (1) changes to the seven fixed rates and to the two
coefficients y,a change the additive compound by a bounded linear
combination of their differences, with no factors involving
$g,v,I,J$. Variation of constants and Gronwall therefore give
area norm at most $1/2$ at T and a finite bound up to T whenever
these coefficients stay in a sufficiently small neighbourhood of
the frozen tuple with $a=0$.

Cover the compact set of frozen tuples by finitely many balls
of half the available radii. At any starting time use the tuple
of the actual seven rates and $\min(y,s)$, with $a=0$.
By (2), $y\le s+K E$ and $a\le E$, the actual coefficients remain
in the corresponding full ball for its chosen duration for all
sufficiently small E. Iteration, choosing a new ball at each
endpoint, gives uniform exponential area decay since the finite
list of durations has positive minimum and finite maximum.
Restoring dilution only multiplies area by $e^{-2mt}$. This
contradicts [36](36_transverse.md) and proves the theorem.

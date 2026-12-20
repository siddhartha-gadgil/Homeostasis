# A two-dimensional argument for the weakly damped family

In the [four-stage theorem](15_four_stage.md) it suffices to assume
\[
                        q\to0,\qquad h\to\infty,\qquad r\to\infty .
\]
There is **no restriction on their relative speeds**. The equilibrium
amounts $a,z,t,p,c,y$ still belong to compact positive ranges and
$d,i,n$ are bounded above. Work at zero dilution above threshold,
in the fixed-total class, with the usual stationary boundary exception.

Use the notation of the [tracking argument](16_tracking.md), including
$\epsilon=1/r$ and $\nu=1/h$. If $qr$ stays bounded below that proof
already applies. It suffices by subsequences to treat $q=o(\epsilon)$.
We show that interior omega sets avoiding equilibrium contain periodic
orbits and that every such orbit attracts a neighborhood. Connectedness
will exclude them. All bounds are uniform along arbitrary sequences
of compact invariant subsets of the interior, including periodic orbits.
The pointwise active-pool proof in the tracking argument applies without
any growth restriction on r: its only use of a large r after the
short-interval improvement is that $R\ge1/2$ outside a set of negligible
relative length when the average Y tends to zero. No normalized
averages are used in this note.

## Two slow coordinates

Write $b=(zZ,tT,pP,cC_1)^\top$, $x=\mathbf1^\top b$ and
$w=a(A_1-1)-y(Y-1)$. Let $l=z+t+p+c$. Direct substitution gives
\[
\begin{aligned}
 y(Y-1)&=a(A_1-1)-w,\quad
 H=1-\nu(a(A_1-1)+x-l),\\
 R&=1+\epsilon(w+x-l-c(C_1-1)),\\
 x'&=D=q(A_1-Z),\qquad w'=H-C_1-D,\\
 aA_1'&=-D+(1+n)(H-A_1Y),\qquad
 b'=\mathcal M(R)b+e_1D.
\end{aligned}
\]
The generator $\mathcal M(R)$ has the following transitions on the four
coordinates in order:
\[
 1\to2:(1+d)/z,\quad 2\to1:d/t,\quad 2\to3:1/t,\quad
 3\to4:(1+i)R/p,\quad 4\to3:i/c,\quad4\to1:1/c.
\]
The bounds already proved give $x=O(1)$, $A_1=O(1/\sqrt q)$,
$D=O(\sqrt q)$, $H=O(1)$. Also $A_1+Y$ is uniformly bounded below:
at a minimum approaching zero, H tends to one, the derivative of
$A_1$ is bounded below by a positive constant and that of Y is
bounded below by $-o(1)$, impossible.

Although R need not be bounded above, its variation on each unit
interval is $O(\epsilon)$ by the formula for R and bounded $w'$.
The evolution of $\mathcal M$ contracts exponentially on zero-sum vectors,
with fixed constants. If $R\le2$ throughout a unit interval, use the
common third row as in the tracking proof. Otherwise $R\ge1$ throughout.
There is then a common fourth-row lower bound. From states 1 and 2
reach 3 during the first half of the interval by paths with bounded
rates up to entry. From 3 the probability of reaching 4 within a half
unit is uniformly positive since its sole exit rate is bounded below.
Require no exit from 4 after this jump, which has uniformly positive
probability. Include the path staying in 4 for the full interval.
These estimates also apply when the time dependence comes from
the first of two trajectories.

In fact $RP=O(1)$ pointwise. When R exceeds two, it is at least
half its final value on the preceding unit interval. Integrate
$pP'=T+iC_1-(1+i)RP$ there using bounded initial P and inputs.
This proves the claim and yields $R'=O(\epsilon)$ from
$rR'=H-C_1-c C_1'$. The stationary vector $b_*(x,R)$ of the tracking
proof has uniformly bounded first and second derivatives for bounded
x and all $R\ge0$. Thus by the zero-sum estimate
\[
                b=b_*(x,R)+O(\sqrt q+\epsilon)
\]
uniformly on complete trajectories.

## Projection on compact invariant sets

Compare two complete trajectories. The same estimates below apply to
the variational equation. In the equations for differences use
arithmetic means for both factors in the difference of $A_1Y$.
Writing $\delta A$ for $\delta A_1$, the scalar equation is
\[
 (\delta A)'=-L\delta A+M\delta w+
              (q\delta Z-(1+n)\nu\delta x)/a,\quad
 L=(q+(1+n)(\nu+\bar Y+a\bar A_1/y))/a,\quad
 M=(1+n)\bar A_1/(ay).
\]
Here $L\ge L_0>0$ and $0\le M\le K L$ uniformly. The b equation
uses the first trajectory's generator and adds forcing
$(1+i)P_2(e_4-e_3)\delta R+e_1\delta D$.
Subtract $e_1\delta x$ from $\delta b$ to apply the zero-sum
estimate. The extra coefficient $\mathcal M(R_1)e_1$ is bounded.

Fix a positive weight $\lambda$ strictly smaller than half of both
the generator decay rate and $L_0$. Take suprema on negative time
with weight $e^{\lambda t}$ and denote the resulting norms by subscripts
$x,w,A,b$ on a letter U. Integrating forward from the past gives
\[
 U_b\le K(U_x+\epsilon(U_w+U_x+U_b)),\qquad
 U_A\le K(U_w+qU_b+\nu U_x).
\]
For the scalar bound use $M\le KL$ in the integrating factor and
$L-\lambda\ge L/2$. Integrating x and w backward gives
\[
 U_x\le|\delta x(0)|+Kq(U_A+U_b),\qquad
 U_w\le|\delta w(0)|+K\big((q+\nu)U_A+U_b+\nu U_x\big).
\]
Absorption bounds all four norms by a fixed multiple of the initial
projected distance. Projection to $(x,w)$ therefore has Lipschitz
inverse. The projected vector field on a compact invariant set is
Lipschitz for each parameter choice. Extend it componentwise to the
plane. If the set contains no equilibrium it contains a periodic orbit
by Poincaré–Bendixson as in the [transfer proof](14_transfer.md).
Uniqueness and injective projection lift it to a periodic orbit of
the original field.

## The two variational directions along a periodic orbit

Use coordinates $\delta x,\delta w,\delta A,\delta b-e_1\delta x$,
the last vector in the zero-sum space. At each time there is a unique
linear graph over $\delta x,\delta w$ consisting of solutions of the
variational equation with finite weighted past norm. To see existence,
solve the four integral equations just used by contraction. In detail,
given old x,w differences first compute the b difference by its
forward integral on the zero-sum space, absorbing the $O(\epsilon)$
self term by contraction. Then compute the A difference by its
scalar forward integral. Update the two slow differences by the
backward integrals with prescribed endpoints. The Lipschitz bound
of this update, entrywise in the two norms, has first row $O(q),O(q)$
and second row $O(1),O(\epsilon+\nu+q)$. In the norm
$U_x+\sqrt q U_w$ it is a contraction for late members. This proves
the assertion and the previous estimates give uniform graph bounds.

The graph is invariant by translation of the terminal time, since
changing this time by a finite amount preserves finiteness of the
weighted norm. It is periodic with the orbit and continuously
differentiable by transporting a basis and inverting the projected
two-by-two matrix. Write $A_x,A_w,b_x,b_w$ for graph coefficients
of $\delta A,\delta b$, with b here the full four-vector.
They are uniformly bounded, and for the w column the estimates give
$U_x=O(q)$ and $U_b=O(\epsilon+q)$. Write the induced two-dimensional
matrix as
\[
 T=\begin{pmatrix}T_{11}&T_{12}\\T_{21}&T_{22}\end{pmatrix}.
\]
Its first row is $O(q)$, $T_{21}=O(1)$, and
\[
 T_{22}=-a\nu A_w-(b_w)_4/c-T_{12}=O(\nu+\epsilon+q).
\]
Differentiating the A component of the graph along solutions gives
\[
 A_w'=-(L+T_{22})A_w+M+q(b_w)_1/(az)-A_xT_{12}.
\]
Since M is nonnegative and $L+T_{22}\ge L_0/2$, integration from the
past proves $A_w\ge-O(q)$ without an error of order $\nu$.

For the b component differentiation gives
\[
 b_w'=\mathcal M(R)b_w+
  \epsilon(1+i)P(e_4-e_3)(1-(b_w)_4)
  +e_1T_{12}-b_x T_{12}-b_w T_{22}.
\]
Compare with $\epsilon\,\partial_R b_*(x,R)$.
Its derivative is $O(\epsilon(\epsilon+\sqrt q))$, and differentiating
the stationary equation gives
$\mathcal M(R)\partial_R b_*=-(1+i)(b_*)_3(e_4-e_3)/p$.
Both vectors have zero sum. The uniform estimate on $b-b_*$ and
$q=o(\epsilon)$ therefore bound the forcing in the difference
equation by $o(\epsilon)$. Uniform exponential contraction gives
\[
 (b_w)_4/c
 =\epsilon\,\frac{xp}{(p+(z+t+c)R)^2}+o(\epsilon).
\]

## Sign of the average trace

Use ordinary period means denoted by angle brackets. By the equations
for x, T, $pP+cC_1$, $rR+cC_1$,
\[
 \langle A_1\rangle=\langle Z\rangle=\langle T\rangle
                 =\langle C_1\rangle=\langle H\rangle=1+o(1)
\]
where the last equality uses the enzyme total, $h\to\infty$ and
bounded x. Thus $\langle x\rangle$ is bounded below by a positive
constant. Also $R\le1+K\epsilon(1+A_1)$ by nonnegative Y and the
two totals. The fraction of time with $R>2$ tends to zero.
Since x is uniformly bounded, the mean of
$xp/(p+(z+t+c)R)^2$ is uniformly positive. The trace estimate gives
\[
                   \langle\operatorname{tr}T\rangle<0 .
\]

The remaining variational directions decay exponentially in the quotient
by the graph. Indeed subtract the graph applied to the two projected
components from the fast components. In the resulting homogeneous
system on residuals the zero-sum b equation has the same stable generator
with extra coefficients $O(\epsilon+q)$ on b and $O(q+\epsilon\nu)$
on A, by the graph bounds. The scalar A equation has decay L with
$O(\nu+q)$ perturbation and bounded forcing coefficient on b.
Uniform exponential decay follows by variation of constants in the
forward exponentially weighted supremum norm, first bounding A by
its initial value and the b norm, then absorbing the small coefficients
in the b estimate. These estimates hold for any interval length.

The orbit tangent belongs to the graph by boundedness in the past.
Thus one graph multiplier is one. Liouville's formula and the negative
mean trace put the other strictly inside the unit circle. All transverse
multipliers are strictly inside as well by the quotient estimate.
The periodic orbit therefore attracts a relative neighborhood, by
the local return map. The argument is uniform in the sense that no
sequence of nonattracting periodic orbits can exist at late indices.

## Connectedness

For each sufficiently late member every positive initial state tends
to the equilibrium or has omega set containing an attracting periodic
orbit, hence tends to that orbit as a set. Indeed the omega set is
interior by the [boundary argument](04_execution_trace.md), and if
it meets the attracting equilibrium it is a singleton. Each alternative
has an open basin by continuous dependence and local attraction.
Distinct attractors have disjoint basins. The positive fixed-total
class is convex and contains the attracting equilibrium, so no other
basin occurs. Boundary starts other than the stationary exception
have interior omega sets and hence also converge to equilibrium.
This contradicts failure and completes the proof.

# Uniform slow growth with unequal nucleotide and catalytic rates

**Theorem.** There exists $\epsilon>0$ such that, in time units
with $F=1$, global convergence holds whenever $0\le m\le\epsilon$
and $(A,B,C,D,J,N,O)$ is within $\epsilon$ in maximum norm of
\[
                      (2,10,1,5,1/2,1,1).
\]
Both protein totals E,R, both association constants b,k and
transfer dissociation I are arbitrary positive numbers.
Use the closed boundary convention of [04](04_execution_trace.md).

The growth cutoff is qualitative. This extends the scope of
[111](111_slow_growth.md) to a different rate region, where
transfer catalysis is slower than removal and ADP binding to
free EnvZ is much faster. The theorem permits the frequency of
capture and the chance of transfer per capture to vary independently.
The key is to keep the output coefficient fixed in the middle
interval of [136](136_capture_gap.md). The same norm also works
after projection along the fast binding reaction.

## A norm at the closed centre

Use the deviations of [129](129_nine_rays.md) ordered as
$(a,z,t,h,c,r)$, with $p=-a-z-t-h-c$ and $y=-h-c-r$.
Write $U$ for the generator of resetting c to zero at unchanged
$w=c+r$, so $Ux=(e_r-e_c)c$. Let $M$ be the base generator
at the centre, $L=L_0=1/15$, with dissociation I removed.
In these coordinates
\[
 Mx=(10z-31a/15+2h,\ 2a+5t+c/2-11z,\ z-6t,\
             a/15-2h,\ -c/2,\ h)^\top .
\]
For $1/15\le g\le13/10$ the following maps preserve a single
norm ball:
\[
  \mathrm{Id}+Q,\quad \mathcal H=\mathrm{Id}+H,\quad
  \mathrm{Id}+U,\quad \mathrm{Id}+(M+gP)/100 .              \tag{1}
\]
Here $P,Q,H$ are the three generators in 129.

The [integer data](computations/capture137.json) give 171
opposite pairs and lists of signed vertex indices. The
[checker](computations/verify_capture_middle.py) verifies full
rank and both endpoints in (1) along with the three resets.
For every distinct nonzero image it solves for rational weights
on the listed vertices and verifies all six equations,
nonnegativity and sum at most one after scaling by 3000.
There are 712 such images. Use convexity between endpoints.
The data were found from the weighted ball of
[135](135_nucleotide_weights.md) at $q=1$ by adding directions
near $e_r$, closing under resets and adding failed Euler images.
Only the checked final hull is used in the proof.

For $v,I\ge0$ let $T=M+gP+vQ+IU$. The generator $T+lH$
with $l>0$ has trivial kernel. Indeed W from 129 forces $y=0$,
then $10z=2a$, $6t=z$, $2h=a/15$, $c/2=h$.
For nonzero a both p and r have opposite sign to c, contradicting
$gp+vr=(I+1/2)c$. If a vanishes every entry does.
The projected generator $\mathcal H T$ on $y=0$ also has trivial
kernel: $Tx$ would have to be a multiple of $e_h-e_a$, and
$WT=0$ while $W(e_h-e_a)=1/2$. Thus $Tx=0$ and the same
test applies.

Both generators admit small nonexpanding Euler steps. For the
second, compose the step for T with $\mathcal H$ on $y=0$.
Neither evolution, even with continuous time-dependent v and
positive l, admits an interval of constant positive norm. At an
interior time freeze the generator. Each active facet has zero
derivative there, so a small step preserves the minimal face
of the normalized point by relative interiority. Cesàro averaging
in that proper face gives a nonzero kernel vector as in 129.
For the projected evolution take faces of the section $y=0$.

## Restricting any sequence of failures

Suppose there are failures tending to the centre and $m\to0$.
Scale $E=1$. Use compact interior omega sets disjoint from the
equilibrium as in 04. Write $g=br_*$ at the positive equilibrium.
By [71](71_small_pools.md), k stays bounded below.

We detail why 135 is available on **both sides** of the centre
despite some non-strict hypotheses in its statement. Use
$q=0.501$ for $g\le1/15$ and $q=1.6$ for $g\ge13/10$.
Both tests of 135 are strict at the respective endpoints even
at $I=0$, with favourable slopes toward the corresponding tails.
We will also use $q=2$ when the retained g is zero and the
effective dissociation is at least 2. All three choices have
$q>1-J/O$ near the centre.

In the proofs of 129, 130, 133 and 135 use directly the following
strict comparisons at the centre, which persist nearby:
\[
\begin{gathered}
 J<A,\ CF<BO,\quad qJ<\min(A,D),\quad
 B\gamma<K,\quad 2(\gamma+\theta\sigma)<\beta,\quad
 C/(D+F-K)<1/3,\quad C(1-\sigma)>qJ\sigma,\\
 B(1-d)>K,\quad D+F-K>(1-d)L_0,\quad
 N>J+L_0,\quad \min(A,D+F)>O+J,\quad
 Fd<J,\quad 2Fd<O,\quad \lambda<J .
\end{gathered}
\]
Here d is as in 135, so $(1-d)C=d(D+F-K)$ identically.
The remaining tilted-ray estimate uses $D\sigma-C\gamma\le
K\sigma$ as before. In the mixed family of 135, if $x=Fv_t>O$
the signed z coefficient $Q_0$ may be negative. When negative,
use zero lift and pay the full shortage by pure c. The cost
derivative at c zero is at most $-x+2(x-O)$, and at c one at
most $-\rho J-x+2(x-O)+\rho O\le-\rho J+F-O+\lambda<0$.
For $x>O$ with $Q_0\ge0$ the same upper bounds work by dropping
the lift saving. Thus no ordering between F and O is needed.

Consequently failures require $1/15<g<13/10$. Moreover
$I+bp_*<2$: otherwise use the other transfer secant of
[132](132_chemical_coefficient.md). Retain $v=bp_*$ in the
base generator, take g zero there and $q=2$. In the lower slack
calculation replace I by $I+v$ and add $vw\ge0$. The upper
test at $c=w$ is unchanged. On pure c the decay increases by v.
On simplex families the extra $v(w-c)$ vanishes at one and fits
in the remaining mass at zero. The P reset is allowed since
$q-\delta>1$ and $X\ge0$ on base rays, with $t\le X$
there, and $-X=0$ or 1 on simplex families. This proves the
claimed restriction.

Pass to convergent subsequences of g,I and the equilibrium sensor
fractions. Since $(I+J+m)c_*=gp_*$, $Ft_*=(J+m)c_*+mp_*$,
$Cz_*=(D+F+m)t_*$, $(A+m)a_*=Bz_*-mh_*$ and
$Oh_*\le Jc_*$, vanishing $p_*$ would contradict $E=1$.
Thus b is bounded. By [06](06_logarithm.md),
$y\le L_0/k+(1+\alpha)a+z+\theta t+(\alpha+\beta)h$
in absolute concentrations on the sets and at equilibrium.
Hence y stays bounded, $Oh_*=Jc_*-m(y_*+h_*)$ and the limiting
$a_*,h_*$ are positive. The balance $ky_*a_*=(K+m)h_*$
gives $L=ky_*\to1/15$. Also $bR=g+b(y_*+c_*+h_*)$ stays
bounded. Take subsequences for b, $bR$ and k, allowing $k\to\infty$.

## The interval where some ADP-bound sensor is available

Choose complete trajectories through maxima of the certified norm
of the error on each set, at time zero. Divide deviations by that
positive maximum, writing x for the resulting normalized vector
and hats for absolute concentrations. Its exact equation is
\[
 x'=(T_n+k\hat a H)x,\qquad
 T_n=M_n+gP+b\hat p Q+IU-m\,\mathrm{Id},
\]
where $M_n\to M$ includes the actual equilibrium coefficient L.
The matrices $T_n$ are uniformly bounded. By (1), the upper norm
derivative is at most $o(1)$ uniformly since the H term is
nonexpanding at any speed. Thus $\|x\|\to1$ uniformly on each
compact negative time interval. No bound on the time to approach
the omega set is being used.

In absolute concentrations $\hat a+\hat h,\hat y+\hat h,\hat z,
\hat t,\hat c,\hat p$ have bounded derivatives by the balances
and bounded $bR$. If k diverges, $\min(\hat a,\hat y)\to0$
uniformly: both derivatives are bounded above by a constant minus
$k\hat a\hat y$, so at a maximum of the minimum on the compact
set the product times k is bounded (otherwise both increase going
backward). Hence $\hat h$ is uniformly close to the minimum of
the two sums. For bounded k the individual derivatives are bounded
directly. Extract locally uniform limits of all these concentrations
on the negative half-line, including $\hat a,\hat h,\hat y$.
The limit of $b\hat r=bR-b(\hat y+\hat h+\hat c)$ exists too.

There must be an open negative-time interval with limiting
$\hat a>0$. Otherwise $\hat h'=10\hat z$ in the limit by the sum
balance. Translate further to the remote past and take a complete
limit. Bounded monotonicity gives constant h there, so $z=0$
and the z row forces $t=c=0$. The $y+h$ row then gives
$y'=-h$, forcing $h=0$ by boundedness. Thus $p=1$, and the c
row forces limiting $b\hat r=0$. But the absolute y bound above
gives $\hat y\le\lim L_0/k=\lim y_*$ in this translated limit,
so limiting $b\hat r\ge\lim g>0$. This contradiction uses only
the slow rows, which pass to limits by integration.

Take a compact subinterval of positive length with $\hat a$
bounded below. For finite limiting k extract a normalized solution
there by bounded derivatives. It has constant norm one and follows
$T+lH$ with $v=\lim b\hat p$ and $l=\lim k\hat a>0$, impossible.
For diverging k the normalized output $y=-h-c-r$ satisfies
$y'=-k\hat a y+O(1)$ there. Hence y tends uniformly to zero
on a shorter interior interval by variation of constants.
The projected vectors $\mathcal H x$ have uniformly bounded
derivatives $\mathcal H T_n x$ since $\mathcal H H=0$, and
$x-\mathcal H x\to0$. A subsequential limit therefore solves
the projected equation on $y=0$ with constant norm one.
This too is impossible by the section argument following (1).
This completes the proof.

# Low effective phosphorylation at all transfer speeds and all growth rates

**Theorem.** Fix compact positive ranges for $A,B,N,O$, a positive
lower bound for $D+F$ and a finite upper bound for $C/(D+F)$.
There exists a common $\delta>0$ such that
\[
                          f=\frac{CF}{D+F}<\delta
\]
gives global convergence for **every** $b,k,I,J,E,R>0$ and every
$m\ge0$. At positive dilution all nonnegative starts tend to the
positive equilibrium. At zero growth use the fixed totals and the
[closed classification](04_execution_trace.md), with its stationary
boundary exception above the threshold.

In particular the effective rate at which free EnvZ acquires a
phosphate need not be compared with the rate at which the transfer
complex dissociates or releases OmpR-P, nor with the growth rate.
The constants that remain controlled concern the nucleotide states
of EnvZ and release from the dephosphorylation complex. The result
does not estimate the size of the sufficient rate interval.

## Remaining regime and notation

Suppose failures occur with $f\to0$. By [92](92_relative_turnover.md),
[93](93_closed_resets.md), [94](94_two_correlations.md) and
[95](95_slow_release.md) we need only treat
\[
   m_{\rm phys}/f\to0,\quad
   J_{\rm phys}/f\text{ in a compact positive range},\qquad
   I_{\rm phys}/f,\ kQ/f\text{ bounded}.
\]
Here concentrations are scaled so $E=1$,
$Z=a+h+z+t,\ u=y+h$, and $Q=\max Z$ on the support supplied
by [36](36_transverse.md) together with the equilibrium. Use time
$f t_{\rm phys}$. Letters $m,I,J,b$ below denote rates in that
time scale, other rates keep their physical values. Write
\[
 r_0=C/(D+F),\quad s=(1+B/A+r_0)^{-1},\quad
 \pi=(B/A)s,\quad \beta=O/(N+O).
\]
Pass to convergent subsequences of bounded parameters. The same
letters denote limits when working with limiting equations.

The estimates in 95 give
\[
 c\le KQ,\quad m\le KQ,\quad |Z'|\le KQ,\quad
 ky/f,\ ka/f\le K .
\]
In particular $h\le KfQ$ by its equation and $mu\le KQ$ by
maximizing u. Thus $|u'|\le KQ$. Tracking the two stable
nucleotide rows of 90 gives
\[
                a=\pi Z+o(Q),\qquad t/r_0=sZ+o(Q).             \tag{1}
\]
Indeed the driving Z has derivative $O(fQ)$ in physical time,
h is $O(fQ)$ and physical dilution is $O(f)$. Apply the
uniform input gain to the error from the stationary fractions.
All estimates hold uniformly on the supports, including on
translated complete trajectories.

## What a record would require

Use the tangent coordinates and system (1) of 95. For clarity
write $X=\delta Z,\ U=\delta u-\beta\delta h,\ C_1=\delta c$,
and denote the three fast residual rows there by $R_0$, with
$H=\delta h$ its last entry. Put
\[
 g=br,\quad v=bp,\quad
 q_1=\beta\pi ky/f,\qquad w_1=\beta ka/f,\qquad
 \Lambda=I+J+m+g+v.
\]
In particular
\[
 \begin{aligned}
 X'&=-(s+m)X+JC_1+O(R_0),\\
 U'&=-(m+w_1)U+JC_1-q_1 X+O(R_0),\\
 C_1'&=-\Lambda C_1-gX-vU-\beta v H .
 \end{aligned}                                                \tag{2}
\]
The O terms here mean bounded linear combinations of fast rows.
We use a maximum over **all** fifteen tangent determinants of two
variations. Weight them by $\exp(\epsilon_n t)$ in the new time,
where $\epsilon_n>0$ tends to zero. The weighted area propagators
are unbounded for each fixed failure by 36, wedging a transverse
variation with the velocity as in 69. Take arbitrarily late first
records relative to initial data, translating to zero and scaling
so all weighted determinants are bounded by one up to zero,
the past intervals grow to infinite length, and a determinant
has modulus one at zero. Such choices are possible because each
fixed system has bounded coefficients on its own compact support.

Every determinant involving a fast residual tends uniformly to
zero on compact past intervals through zero. Indeed for the fast
pairs and pairs with X,U, the homogeneous part from the fast
block alone has decay $K e^{-ct/f}$ by 95 and all other terms
are uniformly bounded by the record normalization. For pairs
with $C_1$ include the additional scalar damping $\Lambda$.
The only unbounded remaining coefficients are bounded by
$K\Lambda$ and multiply already vanishing fast pairs or pairs
of fast rows with X,U. Their integrated cost is bounded using
$\int_{t_0}^t e^{-\int_s^t\Lambda}\Lambda(s)\,ds\le1$.
Use slightly longer past intervals in these estimates.

Write the three remaining weighted entries as
\[
             Y=X\wedge U,\quad P=X\wedge C_1,\quad S=U\wedge C_1.
\]
In particular Y is uniformly Lipschitz and
\[
        Y'=-(s+2m+w_1-\epsilon_n)Y+J(P-S)+o(1).                \tag{3}
\]
All local errors here and below are uniform on compact past
intervals including zero.

## Rapid damping of the transfer row

First suppose the integral of $g+v$ on every fixed nontrivial
subinterval of the past tends to infinity. In the P,S equations
the terms besides $-\Lambda(P,S)$ and $(-v,g)Y$ are bounded
plus $\Lambda o(1)$ by (2). Integrating gives
\[
             P(t)=-a_n(t)Y(t)+o(1),\qquad
             S(t)=d_n(t)Y(t)+o(1),\qquad 0\le a_n,d_n\le1 .
\]
Indeed take the convolution from a fixed earlier time with kernel
$\exp(-\int_s^t\Lambda)$ applied to v and g for the coefficients.
The kernel's integral tends to zero, and its products with v or g
have bounded integral with vanishing mass away from the endpoint.
Use the Lipschitz bound to freeze Y. These estimates are uniform
on each smaller compact interval by a finite grid of subintervals.
Now (3) damps Y at a rate bounded below by a positive constant,
up to vanishing error. Integrating from an arbitrarily distant
fixed time shows $Y,P,S$ vanish at zero, a contradiction.

This case always applies if $b\to\infty$. Otherwise on some fixed
interval $\int b(p+r)$ stays bounded along a subsequence. Then p
tends uniformly to zero on interior subintervals because its
upward derivative is bounded by $t/r_0+Ic$. Thus $\int bpr\to0$
there. The equation $p'=t/r_0+Ic-(br+m)p$ gives vanishing integral
of $t/r_0$, hence of Z by (1). Since $Z+c=1-p$, c tends to one
in integral there, impossible in $Z'=Jc-t/r_0+m(1-Z)$ with J
bounded below. For example test this last equation against a
nonzero nonnegative smooth function supported inside the interval.

We may now assume bounded b. Since
$g=b(R_{\rm tot}-u-c)$, where $R_{\rm tot}$ is total regulator,
g varies by a bounded amount on each compact time interval.
If $g(0)\to\infty$ the preceding rapid damping argument applies.
Otherwise g is locally bounded. If $b\to0$ then v vanishes and
g tends locally uniformly to a constant. We address this
triangular case below.

## Rigidity when the transfer row remains dynamic

Take b tending to a positive finite value. We claim
$W=(r+c)/Q$ is locally bounded along the translated trajectories.
It has bounded derivative by the u estimate. When Q stays bounded
below this follows from local boundedness of g. When $Q\to0$,
$p=1-O(Q)$ and $c/Q$ is bounded. The equation for $c/Q$ then
precludes W diverging on a unit interval since the positive
source $bp(W-c/Q)$ would diverge uniformly. This proves the claim,
also on future intervals, since the base trajectories are complete.

Put $z_0=Z/Q,\ c_0=c/Q$, and along a subsequence write
\[
 \mu=\lim m/Q,\quad \nu=\lim mu/Q,\quad
 \lambda=\lim\beta\pi kQ/f,\qquad
 q_0=\lim\beta\pi kR_{\rm tot}/f .
\]
The limit defining $\nu$ is constant in time by $|u'|\le KQ$.
The last limit is finite by the shifted bound and local boundedness
of W. We have $\mu Q=0$ for limiting Q, and $\nu=0$ if
$\lambda>0$. The scaled concentrations converge locally uniformly
after extraction by the bounds above. For the W equation use
$(u-\beta h)'=Jc-\beta kay/f-m(u-\beta h)$ and $h=o(Q)$.
Thus on the entire line the limits satisfy
\[
 \begin{aligned}
 z_0' &= J c_0-s z_0+\mu,\\
 W' &= (q_0-\lambda W)z_0-Jc_0+\nu,\\
 c_0' &= b p(W-c_0)-(I+J)c_0,\qquad p=1-Q(z_0+c_0).
 \end{aligned}                                                 \tag{4}
\]
Moreover $q_1\to q_0-\lambda W\ge0,\ w_1\to\lambda z_0$
locally uniformly. The shifted weight of 90 gives
\[
              D=s-q_0+\lambda(W+z_0)\ge0 .                    \tag{5}
\]
Indeed $y\le Af/(Bk\beta)+L_1$ in the notation of 93, and
$L_1=Z+o(Q)$ by (1) and the h bound. Multiply by $\beta\pi k/f$.

If $\lambda>0$ the trajectory of (4) is bounded since
$\lambda W\le q_0$. When $\lambda=0$ and $Q=0$, $p=1$ and
bounded $c_0,W'$ in (4) imply bounded W by the same unit interval
argument. For $\lambda=0$ and $Q>0$ the limiting W need not
a priori be bounded on the entire line. We handle this point next.


### The possible unbounded end

For locally bounded g take limits of the three area entries on
the entire past by local compactness in (2). Write $q,w$ for the
limiting $q_1,w_1$ hereafter. The bounded solution has at least
one nonzero entry at zero and satisfies
\[
 \begin{aligned}
 Y'&=-(s+w)Y+J(P-S),\\
 P'&=-(s+\Lambda)P-vY,\\
 S'&=-(w+\Lambda)S-qP+gY,\qquad \Lambda=I+J+g+v .
 \end{aligned}                                                 \tag{6}
\]
If $b\to0$ the same compactness applies, taking bounded local
limits of $q_1,w_1$ or weak limits against integrable tests.
Here $v=0$ and g is constant, so P vanishes by damping from
the infinite past. The remaining system is a constant two-row
matrix with negative trace and positive determinant shifted by
$-w$ times the identity. Its bounded past solution is zero.

For positive limiting b, $\lambda=0,Q>0$, we have $\mu=0$ and
$D=s-q_0\ge0$. Put $z_{\max}=J/(Q(J+s))$. Then
\[
      z_0'=J/Q-(J+s)z_0-Jp,\qquad
      (W+z_0)'=\nu-Dz_0 .
\]
In particular $z_0\le z_{\max}$. If $\nu\ge D z_{\max}$,
$W+z_0$ is nondecreasing, hence bounded on the past. Unless
$\nu=D=0$ this is impossible. Indeed any past limit trajectory
has constant sum and hence either no solution or
$z_0=z_{\max}$ and $p=0$. But
$p'=Q(s z_0+I c_0-bp(W-c_0))$ precludes this. When both
constants vanish the sum is constant.

If $\nu<D z_{\max}$, then $z_0\to z_{\max}$ along every sequence
of times with $W\to\infty$. On fixed preceding windows W diverges
uniformly by bounded derivative, so p tends to zero there by its
scalar equation and boundedness. Integrate the stable equation
for $z_0$ from arbitrarily far back. Thus $(W+z_0)'$ is bounded
strictly below zero whenever $W+z_0$ is sufficiently large.
Unboundedness anywhere on the line therefore implies
$W\to\infty$ at the past end.

In that event $g=bQ(W-c_0)\to\infty$ there. Equation (6) has
no nonzero bounded past solution. Indeed take the supremum B
of all three absolute entries up to a sufficiently negative
time on which $g\ge K_0$ throughout the past. Integrating P
and $S-Y$ from the past gives
$|P|+|S-Y|\le K B/K_0$, because the term gY cancels the large
damping applied to Y and $|Y'|\le KB$. Now integrate
$Y'=-(s+w+J)Y+J(P-(S-Y))$ to get the same bound on Y.
Taking $K_0$ large forces B zero, a contradiction. This leaves
only bounded solutions of (4).

### Every bounded whole-line solution of (4) satisfying (5) is constant

We give details because in this limit dilution may leave a source
even though the coefficient of every dilution loss vanishes.
The equilibrium equations are
\[
 c_*=(s z_*-\mu)/J,\quad
 W_*=c_*+(I+J)c_* /(b p_*),\quad
 (s-q_0+\lambda W_*)z_*=\mu+\nu .                             \tag{7}
\]
As $z_*$ increases from $\mu/s$, $W_*$ increases from zero to
infinity, stopping at $p_*=0$ for positive Q or taking
$z_*\to\infty$ for zero Q. On a bounded complete trajectory p
is bounded below by a positive constant. Otherwise a limiting
complete trajectory reaches zero, forcing $Q>0$ and $z_0=0$
by its equation, then $c_0=0$ by the first equation of (4),
incompatible with $p=0$.

For $\lambda>0$ the last equation of (7) has a solution on
the branch $d=s-q_0+\lambda W_*\ge0$. Indeed the product
starts at most at $\mu$ since $q_0\ge0$ and increases to infinity
once the factor is nonnegative. At $\mu+\nu=0$ use $z_*=0$
if $q_0\le s$, and the positive root $d=0$ otherwise.
When $q_0\le s$ and both sources vanish, $(W+z_0)'=-D z_0\le0$
with $D=s-q_0+\lambda(W+z_0)$. A past limit trajectory has
$z_0=0$, then $c_0=W=0$, so the original trajectory vanishes.
In all other cases D is strictly positive on the compact closure.
In fact $D'=\lambda(\mu+\nu+\lambda z_0^2-Dz_0)$, so a zero
would force vanishing sources and $z_0=c_0=W=0$, requiring
$q_0=s$. This case was just settled.

For $\lambda=0$ and $D>0$ use $z_*=(\mu+\nu)/D\ge\mu/s$.
For positive Q this lies strictly below $z_{\max}$ by the
preceding past-limit argument. For $D=0$ boundedness requires
$\mu+\nu=0$ and $W+z_0$ is constant. Choose the unique
equilibrium from the first two equations of (7) with that sum.

Write $X=z_0-z_*, U=W_*-W,C_2=c_0-c_*$, and
$P_2=-X-C_2,\ L_2=-U-C_2$. Up to derivatives of bounded state
functions, denoted by $\simeq$ as in 94,
\[
 XU\simeq\frac{w_*U^2+d X^2}{D},\qquad w_*=\lambda z_*,
 \quad D=w_*+d+\lambda(X-U).
\]
This is (3) of 94 since
$(X-U)'=(w_*+\lambda X)U-dX$. In the constant-sum case with
$D=0$, simply use $X=U$. Also
\[
 JC_2=X'+sX=U'+\lambda z_0 U+(q_0-\lambda W_*)X .
\]
In particular $XC_2\simeq sX^2/J$ and $UC_2$ is nonnegative
up to a derivative. Here $q_0-\lambda W_*\ge0$ because for
$\lambda>0$, $\nu=0$ and
$(q_0-\lambda W_*)z_*=Jc_*$.

For $Q>0$, apply the concave tangent calculation (2) of 94
with normalized variation scale Q for p, which equals
$p_*+Q P_2$. Explicitly,
\[
 b p L_2=(s-I)X-(I+bQ(W_*-c_*))P_2-P_2' .
\]
The concavity numerator is $Q s z_0+I(1-Q z_0)$ because
$\mu=0$. The tangent at $-(1+s/J)X$ therefore gives
$P_2 L_2$ nonpositive up to a derivative.
But $P_2 L_2=XU+XC_2+UC_2+C_2^2$ bounds
$sX^2/J+C_2^2$ from below up to derivatives.
For $Q=0$ use instead $C_2'=-bU-(b+I+J)C_2$, so
$UC_2\simeq-(b+I+J)C_2^2/b$.

Both arguments imply square integrability of $C_2$ over the
whole line. Thus $C_2\to0$ at both ends by uniform continuity,
and $X\to0$ by its stable scalar equation. The derivative
$C_2'$ tends to zero as well by bounded second derivative.
Since $p_*>0$, the transfer equation gives $U\to0$ at both
ends. The integrated derivatives now cancel, so the same
inequalities force $C_2$ identically zero, then $X=U=0$.
This proves the rigidity assertion.

## The topological contradiction

In (6) the coefficients are now constant and
$q=q_0-\lambda W_*\le s$. The characteristic polynomial of
the three-row tangent system underlying (6) is
\[
 (x+s)(x+w)(x+\Lambda)+Jg(x+w)+Jv(x+s-q).
\]
All roots have negative real part apart from at most one
simple zero. Indeed the quadratic and linear coefficients are
positive and their product exceeds the constant term. For the
two added terms this follows from $s+w+\Lambda>w,s-q$.
Apply the cubic Routh--Hurwitz test, or factor out x if the
constant term vanishes. Thus all pairwise sums have negative
real part. The area equation (6) has only the zero bounded
past solution, contrary to the record. This excludes the last
case permitted by the basin boundary of 36 and proves the theorem.

The [symbolic check](computations/verify_uniform_phosphorylation.py)
verifies the remaining area block, characteristic polynomial,
transfer identity, concavity numerator and output product identity.
The limiting and topological arguments are analytical.

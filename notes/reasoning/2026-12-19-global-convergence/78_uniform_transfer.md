# Slow phosphotransfer forces convergence at arbitrary protein totals

Fix compact positive ranges for the seven rates $A,B,C,D,F,N,O$
in the [physical notation](04_execution_trace.md). There exists
$\delta>0$ depending only on these ranges such that
\[
       \boxed{\displaystyle
       \min\{J,\ b(E+R)J/(I+J)\}<\delta}                      \tag{1}
\]
implies global convergence for **all** positive totals E,R, all
positive $k,b,I,J$ satisfying (1), and every dilution rate $m\ge0$.
Here R is total regulator, I is transfer dissociation, and J is
release of phosphorylated regulator from the transfer complex.
Allow arbitrary nonnegative starts at positive dilution. At zero
dilution impose the totals and use the closed classification of
04, including the stationary boundary exception above threshold.

In particular sufficiently slow catalytic release J suffices
even if the amounts of both proteins, both association rates
and the transfer dissociation rate can be varied without bound.
This removes the upper bound on $kE$ in [69](69_slow_area.md).
It does not provide a numerical value of the threshold or a
uniform convergence time. Slow catalysis need not mean small
absolute flux when the protein pools are large.

## Reduction to small feedback from the transfer complex

Scale all concentrations by k, replacing b by $b/k$. Thus $k=1$
and (1) is unchanged. Suppose there is a sequence of failures
with the minimum $\eta$ in (1) tending to zero. Pass to
subsequences throughout, with the seven rates converging.
By 69 we may assume $E\to\infty$. Also $E/R$ stays bounded.
Indeed by [74](74_output_graph.md) and [72](72_transfer_limits.md),
a subsequence with $E/R\to\infty$ would have $bE,J$ bounded above
and away from zero and I bounded above, contrary to (1).
In particular $\min(E,R)\to\infty$. Dilution stays bounded by
[40](40_diameter.md).

Use the compact invariant support in the prescribed class given
by [36](36_transverse.md), disjoint from equilibria. Include
the positive equilibrium (star) in pointwise bounds. Write
\[
 X=(a,z,t,h)^\top,\quad u=y+h,\quad j=Jc,\quad
 p=E-c-\mathbf1^\top X,\qquad r=R-c-u .
\]
In the notation of 69,
\[
 X'=(\mathcal L(y)-m\,\mathrm{Id})X+e_z(j+mE),\qquad
 u'=j-Oh-mu,\qquad c'=bpr-(I+J+m)c .
\]
Write $\Delta$ for deviations from equilibrium and let M be the
maximum of the absolute deviations of X and u, using the maximum
norm. It is positive since the scalar c equation damps differences
when these variables coincide. The difference equation is
\[
 (\Delta c)'=-(I+J+m+b(r+p_*))\Delta c
                 -br\mathbf1^\top\Delta X-bp_*\Delta u.
\]
By comparison from the infinite past,
\[
 j\le\eta E,\qquad \|\Delta c\|_\infty\le 4M,\qquad
                      \|\Delta j\|_\infty\le4\eta M .           \tag{2}
\]
Use $c\le\min(E,bER/(I+J+m))$ for the first, and bound the
forcing coefficient either by the damping or by $b(E+R)$.

If m stays bounded below, $u=o(E)$ by its equation. The z source
gives $z\ge\kappa E$, hence $a+h\ge\kappa' E$ from
$(a+h)'=Bz-Aa-m(a+h)$. Thus $a\gtrsim E$ and $y=o(1)$ by
$y'=j+Nh-(a+m)y$. The difference equation for y now gives
$\|\Delta y\|_\infty=O(M/E)$, and the u equation with
$h=u-y$ gives $\Delta u,\Delta h=o(M)$. The stable linear
system for $x=(a+h,z,t)$ in [71](71_small_pools.md) forces
$\Delta x=o(M)$, a contradiction. Hence $m\to0$.

## Size of the sensor subsystem

Put $\epsilon=j_*+mE$ and $j_m=\sup j$. The stable x system
and the shifted weight in [06](06_logarithm.md) give
\[
                  u,|X|=O(1+j_m+mE)=O(1+\epsilon).           \tag{3}
\]
Indeed at a maximum of u at time zero, $Oh(0)\le j_m$ and
$O\int_{-T}^0 h\le T j_m$ for every $T>0$. In the stable x system
the forcing is linear in $h,j+mE$, so summing over past unit
intervals gives $|x(0)|=O(j_m+mE)$. The shifted weight gives
$y(0)\le s_0+K|x(0)|$, with $s_0=A CF/(B(D+F)\beta)$,
$\beta=O/(N+O)$. This bounds u everywhere and then x everywhere.
Use $j_m\le j_*+4\eta M$ to absorb the last error, as in
[74](74_output_graph.md). The equilibrium satisfies
\[
        a_*\asymp\epsilon,\qquad h_*=O(j_*),\qquad y_*=O(1).
\]
Here $Oh_*\le j_*$ and $a_*y_*=(N+O+m)h_*$. The linear x
equations give the upper bound, and $z_*\gtrsim\epsilon$ together
with $Bz_*=(A+m)a_*+mh_*$ gives the lower bound.

## A common energy identity when the supply stays positive

First suppose $\epsilon$ stays bounded below. Take complete
trajectories through points attaining M. Divide deviations by M
and pass to limits. Denote the normalized deviations of $a,h,y,u$
by $A_1,H,Y,U$ with $U=H+Y$. The normalized x and u deviations
are uniformly Lipschitz by (2) and the linear balances. Below we
justify convergence on compact time intervals of the individual
coordinates as well. The limit is nonzero at zero. By (2) the
transfer flux deviation disappears. Consequently
\[
 U'=-OH,\qquad
 \begin{pmatrix}A_1\\Z\\T\end{pmatrix}'=
 M_0\begin{pmatrix}A_1\\Z\\T\end{pmatrix}-e_a H',\qquad
 M_0=\begin{pmatrix}-A&B&0\\ A&-B-C&D\\0&C&-D-F\end{pmatrix},
\]
where Z,T are normalized z,t deviations. The symmetric positive
weight $P=\mathrm{diag}(1,B/A,BD/(AC))$ makes $-PM_0$ symmetric
positive definite by the two reversible edges and exit F.
As in [12](12_large_enzyme.md), the diagonal resolvent at a is
therefore a sum of $r_i/(s+\lambda_i)$ with $r_i,\lambda_i>0$.
On bounded complete solutions put $v_i'=H-\lambda_i v_i$ with
bounded past. Then
\[
 A_1=-\sum_i r_i v_i',\qquad
 A_1 H=-\mathcal S'-\sum_i r_i(v_i')^2,\qquad
 \mathcal S=\tfrac12\sum_i r_i\lambda_i v_i^2 .                \tag{4}
\]
The formulas hold also for Lipschitz signals by integration by
parts. In each application we construct a continuous bounded
quantity $\mathcal B$ along the limit with
$A_1H\ge\mathcal B'$. Thus $\mathcal S+\mathcal B$ decreases.
On backward and forward limit trajectories its value is constant,
so $v_i'=0$ and H is constant. Boundedness of U forces $H=0$.
The sensor equations then give $A_1=Z=T=0$. We check below that
this also forces $Y=0$ on those trajectories. The energy has the
same value at both ends, so the entire trajectory must be zero.
Here limit trajectories can be obtained by translation and compact
convergence, including the bounded filters and energy, with all
identities below applying to each translate limit.

### Finite positive limiting supply

All concentrations in X,u are bounded and the normalized
derivatives are bounded by the equations. Write $d=\lim M$,
$a_0=\lim a_*>0$, $y_0=\lim y_*$.
The limiting equation is
\[
        Y'=NH-(a_0+d A_1)Y-y_0 A_1 .                          \tag{5}
\]
If $y_0>0$, then $\lim j_*>0$. Use $K=a_0 y_0$,
$y=y_0+dY$ and $v=y_0+dU$. Both y and v are bounded below
by positive constants. For y use its equation with positive
limiting inflow j and bounded a. For v take a minimum on the
compact closure of all translates, where $U'=0$ implies $H=0$
and $v=y$.

For $d>0$ define
\[
 \mathcal B=\frac{1}{d^2}\left(
       v\log(v/y)+y-v+
       \frac K O\left(\frac{v-y_0}{y_0}-\log(v/y_0)\right)\right).
\]
Equation (5) gives
$d A_1=K(1/y-1/y_0)+NdH/y-(\log y)'$.
Using $v'=-dOH$ and $v-y=dH$ yields
\[
 A_1 H-\mathcal B'
    =\left(\frac{K}{yv}+\frac N y\right)H^2
                 +\frac O d H\log(v/y)\ \ge0 .                \tag{6}
\]
At $d=0$ use the continuous extension
$\mathcal B=H^2/(2y_0)+K U^2/(2O y_0^2)$, with the last term
on the right of (6) equal to $OH^2/y_0$. This also follows
directly from (5). In either case (5) with $H=A_1=0$ and
constant Y forces $Y=0$, completing the energy argument.

If $y_0=0$ and $d=0$, (5) and $H'=U'-Y'$ form a stable
two-state system (trace $-a_0-N-O$, determinant $a_0 O$).
If $y_0=0$ and $d>0$, then $h_*\to0$ so $H,Y\ge0$. Thus
$U\ge0$ decreases. On a backward limit trajectory H vanishes,
so $A_1=0$ by (4) and $Y=0$ by (5). Hence U is identically
zero. In both cases all remaining deviations vanish.

### Diverging supply

Here $a_*\to\infty$ and $M=O(a_*)$. Put $D_1=a-y$ and
\[
        \phi(D_1)=(D_1+\sqrt{D_1^2+4a_*y_*})/2 .
\]
The normalized deviations of $D_1=a+h-u$ are uniformly Lipschitz.
For $e_1=a-\phi(D_1)$ the equations give
$e_1'=-(y+\phi)e_1+O(M)$ since $ay-a_*y_*=(y+\phi)e_1$
and $0\le\phi'\le1$. At a maximum of $|e_1|\ge\gamma M$ on
the invariant set, for any fixed $\gamma>0$, the damping must
diverge. For bounded M use $\phi=a_*+O(M)$. For diverging M
use $y=\phi-D_1+e_1\ge e_1$ when $e_1>0$, and $\phi\ge|e_1|$
otherwise. This contradicts stationarity. Hence $e_1=o(M)$.
The two projected deviations divided by M are Lipschitz functions
of the normalized difference with slopes in $[0,1]$ and $[-1,0]$.
They vanish at difference zero. This gives the required compact
convergence and Lipschitz limits by subsequence extraction.

If $M/a_*\to0$, then $Y=0$ since
$|\phi-D_1-y_*|=y_*|\phi-a_*|/\phi=o(M)$. Here $H=U$ and $U'=-OU$, so U is zero on
a bounded complete solution and the stable sensor equations
conclude.

Otherwise $a_*/M\to\alpha>0$, $M\to\infty$. The projected
product gives $Y\ge0$, $A_1\ge-\alpha$, $(A_1+\alpha)Y=0$.
Choose $L>\sup|A_1|$ and put
\[
 \mathcal B=(\alpha\max(U,0)+L\max(-U,0))/O .
\]
For $U>0$, $A_1 H+\alpha H=(A_1+\alpha)U\ge0$. For $U<0$,
$H=U-Y<0$ and $A_1H\ge LH$. At $U=0$ the derivative of U
vanishes almost everywhere on this level. Hence
$A_1H\ge\mathcal B'$ almost everywhere. When $A_1=0$, the
product forces $Y=0$. This finishes the argument using (4).

## Vanishing supply

Finally let $\epsilon\to0$. By (3) both y and X are bounded.
Define a constant scaling of the c variation by
$\sigma=\max(1,J/\epsilon)$. We claim, uniformly on the support,
\[
 J/\sigma\le\epsilon,\qquad
 \sigma b(r+p)\le K L,\quad L=I+J+m+b(r+p),\qquad
                         \Delta j=o(\epsilon).                 \tag{7}
\]
The middle bound is immediate for $\sigma=1$. Otherwise
$c_*\le\epsilon/J<1$, so $p_*\sim E,r_*\sim R$ by (3), and
\[
 \frac{\sigma b(E+R)}{I+J+m}=
 \frac{j_*}{\epsilon}\frac{E+R}{p_*r_*}=o(1).
\]
For the last assertion, if $c_*\to\infty$ use
$J/\epsilon\le1/c_*$ and $\Delta c=O(1)$ by (2)–(3).
For bounded $c_*$ use the same equilibrium calculation with
$J/\epsilon$ in place of $\sigma$, and the difference equation
for c. This covers all subsequences.

The transient system for X now has input
$j+mE=\epsilon(1+o(1))$. Its propagator decays uniformly
exponentially because y is bounded, as in 69. Hence
$X=O(\epsilon)$ and $u'=O(\epsilon)$. On any fixed past interval
ending at any chosen points of the supports, pass to a subsequence
with $y\to y_0$ constant. The bounded past limit of $X/\epsilon$
equals the constant solution to
$\mathcal L_0(y_0)X_0+e_z=0$. In particular
\[
                 a/\epsilon\to a_0=B(D+F)/(ACF)>0 .
\]
This holds by the stable response to a unit source into z,
since the frozen h equation cancels the binding terms in the a
equation. The limit is independent of $y_0$.

### Area estimate with the rescaled row

Apply the [area proof](69_slow_area.md) on the transverse
support of 36. For precision, in its equations (2) use the
row C of variations of $\sigma c$ while keeping U and Q the
variations of u and X. Thus everywhere outside L replace
\[
             J\mapsto J/\sigma,\quad
             g\mapsto\sigma br,\quad v\mapsto\sigma bp .
\]
This is a fixed invertible change for each member of the
sequence. In particular $g+v\le K L$ by (7). The four groups
of areas $S=U\wedge C,V=U\wedge Q,W=C\wedge Q,T=Q\wedge Q$
(the last denoting all row pairs) have exactly the estimates
(3) of 69 with weight $\exp(\theta\epsilon t)$ for any fixed
$\theta>0$. Indeed the two small couplings $a,J/\sigma$ are
$O(\epsilon)$, the extra rate a from h to a preserves uniform
transience, and integrating $g+v$ against the L damping costs
at most K. No lower bound on $L/\epsilon$ is needed.

Choose $0<\theta<O_0 a_0/(N_0+O_0)$ using limiting rates.
As in 69, the nonnegative transverse growth of 36 implies
unbounded weighted area propagators for each member. Take a first
record of the weighted absolute S arbitrarily large relative to
initial data, normalize and orient so $S(0)=1$, $S'(0)\ge0$,
$|S|\le1$ in the past interval. Its length tends to infinity.
We have $V,W=O(\epsilon)$ and $T=O(\epsilon^2)$. While $S\ge1/2$,
\[
 S'=-(m+L-\theta\epsilon)S+OW_h-g\mathbf1^\top V
                       \le -L/4+K'\epsilon .
\]
As in 69, integration backwards on any fixed past interval
gives $S=1+O(\epsilon)$ and $\int L=O(\epsilon)$ there, with
constants depending on the interval. Thus the L, g and v terms
in the $W/\epsilon$ equation vanish in integrated norm locally.
Its unique bounded past limit is the constant response to
$-a_0(e_h-e_a)$ under $\mathcal L_0(y_0)$, giving
$W_h(0)/\epsilon\to-a_0/(N_0+O_0)$. At the record,
\[
 0\le S'(0)\le -(1-O(\epsilon))L(0)-m+
 \epsilon\left(\theta-\frac{O_0a_0}{N_0+O_0}+o(1)\right)<0 .
\]
This contradiction exhausts the three supply regimes.

The [symbolic checks](computations/verify_uniform_transfer.py)
verify the transfer difference, diagonal symmetrization, (6),
its linear limit and the rescaled area equations.
The [area checks](computations/verify_slow_transfer.py) in 69
verify the exterior equations before the constant row scaling.
These checks are auxiliary to the analytical proof.

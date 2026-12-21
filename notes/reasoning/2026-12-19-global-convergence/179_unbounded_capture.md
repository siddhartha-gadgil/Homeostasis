# Slow ADP exchange at every capture speed and a single output bound

Fix the compact positive ranges of [177](177_rare_adp.md) for
$C,D,F,b,I,J,N,O,E,R$. Use the closed classification of 04.
There is global convergence in both of the following regimes.

1. **Slow ADP exchange.** For all sufficiently small $A+B$,
   with every $k>0$ and $m\ge0$. No assumption on the equilibrium
   or either free pool is needed.
2. **Rare ADP binding.** For all sufficiently small B, with
   every $A,k>0$ and $m\ge0$, provided the positive equilibrium
   has $y_*\ge\gamma$ for a fixed positive $\gamma$. There is
   no lower bound on $r_*$. In particular a lower bound on
   $y_*+h_*-E$ suffices with no upper bound on phosphorylation.

The first conclusion removes all conditions on the capture of OmpR-P
from the slow exchange theorem of [07](07_reaction_coordinates.md).
The second allows free unphosphorylated OmpR to be almost exhausted,
so rapid encounter with this substrate cannot be assumed. These
cutoffs are qualitative. In particular they do not allow the other
rates to range without bounds.

## Slow ADP exchange

Suppose failures as $A+B\to0$. By 177 and
[178](178_rare_return.md) assume $m\to0$, $k\to\infty$. On the
compact invariant sets disjoint from the equilibria we have
$\min(a,y)\to0$ uniformly by 177. Since $X=a+h$ has uniformly
vanishing derivative, every time translate limits along a
subsequence to the fixed-X system of 177. For $Z=E-X>0$ this
gives a stationary solution with $p>0$. For $Z=0$ the only bounded
complete solution has $u=0,\ a=E$. It follows that on every unit
interval, either p or a is bounded below throughout by a common
positive number for all late members. Otherwise translate bad
intervals to $[0,1]$ and use uniform convergence including
$h=\min(X,u)+o(1)$.

Take two complete trajectories on the same set and their differences
$x=\Delta X$ and U in the six reaction coordinates of 07.
Remove common dilution by multiplying both by $e^{m\tau}$ at
time $\tau$. Then
\[
 U'=Q U+(-C,0,0,0,k\bar y,0)^\top x,\qquad
 x'=B(U_4-U_1)+A(U_5-U_6)-(A+B)x
\]
using the row generator Q of 07 and arithmetic means. The following
estimates are uniform even though the fifth row is unbounded.

First, the homogeneous U evolution contracts diameter by a factor
$\theta<1$ over every unit interval. All rows except the fifth
have bounded rates, so a fixed positive input lower bound
propagates along any fixed finite path through these rows with
rates bounded below, allowing fixed positive time at each step,
and persists to the end. If $\bar p$ is bounded below use column
6, which propagates to 3,4,1,2 through such rows by time $3/4$.
Then rows 4 and 6 both feed 5, with combined rate at least N,
giving a common positive column lower bound. If $\bar a$ is
bounded below use column 4, reaching 1,2,3 directly or by a path.
In row 5 the fraction of the input from 4 is bounded below by
$\bar a/(\bar a+\bar y+N/k)$, with total rate bounded below.
Thus the column reaches 5 by time $1/2$ and then 6 as well.
Scalar integration in row 5 justifies both assertions independently
of its maximum rate. The alternative applies already to the first
trajectory with the lower bound halved. A common positive column
in a stochastic matrix gives the stated contraction.

Second, on intervals of length at most one the forced response
from zero has diameter at most $C_0\sup |x|$. Indeed, with M the
running maximum modulus over the other five rows, integration
of the fifth row gives $|U_5|\le M+\sup |x|$, since its forcing
coefficient is bounded by its total incoming rate. The other
five rows now give the bound by Gronwall.

For a fixed small $\lambda>0$ with $\theta e^\lambda<1$, write
$P,L$ for the suprema over $\tau\le0$ of
$e^{\lambda\tau}\operatorname{diam}U,\ e^{\lambda\tau}|x|$.
The unit step gives $P\le\theta e^\lambda P+C_0e^\lambda L$.
Backward integration gives
\[
 L\le |x(0)|+\frac{A+B}{\lambda-A-B}P.
\]
Thus projection onto X has Lipschitz inverse on each set for
late members. Its dynamics is a scalar Lipschitz flow, which
forces a stationary point at a maximum, impossible.

## A single output bound

Take failures with $B\to0,\ y_*\ge\gamma$. By 177 and 178 assume
$m\to0,\ r_*\to0,\ k\to\infty,\ A/k\to0$. The stationary
balances successively give $c_*,h_*,a_*,t_*,z_*\to0$, so
$p_*\to E,\ y_*\to R$ in limiting notation. In particular
\[
 X_*\to0,\qquad ka_*/X_*=(K+m)/(y_*+(K+m)/k)\to K/R.
\]

Use the maximal W argument of 177, with its exact (1),(2).
The upper bound $W'\le C_0 B$ there still holds since the term
$-mX$ is nonpositive and m bounded. Again X freezes in the past
of a maximizing point and the four-coordinate limit is stationary.
If its X is positive then $L-L_*X/X_*<0$ at the maximizing
points for late members, as $L_*\to E+R$. In (2) this implies
$a\le a_*X/X_*$ there, including equality at zero growth.
Thus $a\to0$, $h\to X$. As in 177 this excludes $X=E$
and gives either $ka\to\infty$ or $ka\to KX/y$ with $y<R$,
contradicting $ka_*/X_*\to K/R$. It follows that X tends to
zero uniformly on the sets. Every time translate then limits to
the equilibrium with $y=R$ by the fixed-X argument. The scalar
a equation also gives $v=ka\to0$ uniformly, using the positive
lower bound on y and $Bz+Kh\to0$.

### Projection with a vanishing resting pool

Use coordinates $(W,b_0,v)$ as in 177, where
$b_0=(t,p,c,u)$ and $X=W+L/\alpha$. We give the projection
argument since the derivative of the slow drift need not stay
strict in the limit. For differences of any two complete orbits
in the sets use a small fixed weight $e^{\lambda\tau}$ on the
past as above, this time **without** removing dilution. Denote
weighted supremum norms by $D_W,D_b,D_v$. The four-row equation
has a limiting Hurwitz derivative M in $b_0$, by the fixed-X
lemma with $X=0,\ u=R>0,\ p=E$. Indeed h tends in these
coordinates to W and the dependence through $L/\alpha$ vanishes.
The matrix multiplying the v difference is $O(1/k)$ and that
multiplying the W difference is bounded. Integrating against
$e^{M\tau}$ from the past and taking $\lambda$ below the
exponential decay exponent gives
\[
 D_b\le C_1 D_W+o(1)(D_b+D_v).
\]
The equation $v'=k\{Bz+KX-((A+m+K)/k+y)v\}$ has diagonal loss
at least $k\gamma_0$ for some $\gamma_0>0$ and coefficients
of the other differences bounded by a constant times k. Hence
$D_v\le C_2(D_W+D_b)$. These estimates use bounded complete
trajectories, with coefficients obtained by taking differences
on the shrinking neighborhood of the common limit.

Finally (1) of 177 gives
$|\Delta W'|\le o(1)(|\Delta W|+|\Delta b_0|+|\Delta v|)$
since $A/k,m,1/\alpha\to0$. Integrate backward to obtain
$D_W\le|\Delta W(0)|+o(1)(D_W+D_b+D_v)/\lambda$.
Thus projection onto W has Lipschitz inverse. The same scalar
argument as before proves the second conclusion.

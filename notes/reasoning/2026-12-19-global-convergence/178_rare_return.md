# Rare ADP capture without measurements of the output

**Theorem.** Keep the compact positive ranges for
$C,D,F,b,I,J,N,O,E,R$ of [177](177_rare_adp.md). For any fixed
finite $M>0$ there is global convergence for all sufficiently
small positive B, uniformly over all growth rates and all
$A,k>0$ satisfying
\[
                         k R\le M(F+A).
\]
There is no equilibrium fraction or free pool requirement.
Use the full closed classification of 04, including when no
positive equilibrium exists.

In particular a fixed upper bound on the largest possible rate
of OmpR-P capture per ADP-bound sensor suffices, with ADP
release completely unrestricted. No phosphorylation measurement
is needed. The small-B cutoff is qualitative.

## Where the previous tests apply

Use the notation of 177. Pass to hypothetical failures $B\to0$,
taking compact minimal sets disjoint from equilibrium in the
prescribed interior classes as in 04. Growth tends to zero by
177. If A is bounded below, choose a fixed small $\eta>0$ with
$\eta k R\le A/2$. Then
\[
 (a+(1+\eta)h)'\le BE-Aa/2-\eta K h.
\]
Thus $X=O(B)$ uniformly on these sets and at equilibrium.
The fixed-X argument in 177 gives uniform approach to the same
limiting state with $X=0,\ p=E,\ y=R$. Indeed $Z=E>0$, and
$u'=Jc$ forces c zero at stationarity. Now $ka=O(B)$ by the
a equation and the positive lower bound on y. For differences
from equilibrium, the weighted norm $|\Delta a|+(1+\eta)|\Delta h|$
has uniform exponential decay for the homogeneous rows with
binding coefficient $ky_*$. Their forcing is bounded by
$O(B)$ times the largest deviation just as in 177.
The normalized limiting four-row linearization is Hurwitz,
a contradiction as there.

Hence $A\to0$, so k is bounded. If k stays bounded below,
[07](07_reaction_coordinates.md) applies. Let $k\to0$.
The weak binding argument of 177 up to the use of $W_0$
still shows every translate limits to an equilibrium on the
union of two segments
\[
 z=t=c=h=0,\qquad p=Z,\quad a=E-Z,\quad r=w,\quad y=R-w,
 \qquad Zw=0.
\]
Indeed X freezes, h vanishes and u is nondecreasing in the limit.
This uses no relative smallness of $A,m,B,k$.

## An obstruction to return along the open arm

Suppose some points of the minimal sets tend to a point with
$Z=Z_0>0$. Choose two nested closed intervals about $Z_0$ lying
in $Z>0$, allowing extension beyond E if necessary. On the larger
interval the limiting vector field has an attracting line
of equilibria with this Z coordinate. To check normal attraction,
Z is constant, h decays at rate K, and the pair $(w,c)$ with h
set to zero has linearization
\[
 \begin{pmatrix}0&-J\\ bZ&-bZ-I-J\end{pmatrix}.
\]
This is Hurwitz, and the remaining z,t block driven by c
is Hurwitz since its trace is negative and determinant CF is
positive. Normal contraction is uniform over this interval.

Apply persistence and the local stable foliation of a normally
attracting invariant manifold (see
[Eldering, Kvalheim and Revzen](https://arxiv.org/abs/1711.03646)).
One can extend Z to a circle by replacing Z in the right sides
by a smooth periodic function in the positive range, agreeing on
the larger interval, and work on a bounded tube in the normal
variables. At the limiting field the base dynamics is zero and
the stationary circle is normally attracting. The nearby circle
is a graph in Z. In a common tube its stable projection, written
in the graph's Z coordinate as Q, intertwines the flow with a
scalar autonomous flow on the circle. The projected and actual
orbits approach one another exponentially while they stay in the
tube. The local construction can be made uniform by including
the small parameter changes as frozen coordinates with a smooth
cutoff. In particular $Q-Z\to0$ uniformly on the minimal sets
over the larger interval, since there they approach the limiting
line. Use an ordinary real coordinate chart over these intervals.

Take a recurrent orbit through one of the indicated points (every
point of a compact minimal set is recurrent). As long as its Z
lies in the larger interval it is in the tube. If its projection
is stationary it cannot leave this interval, by the smallness of
$Q-Z$ and the initial margin, and attraction and recurrence force
it to be stationary. Otherwise the projected coordinate is strictly
monotone until exit. Suppose it increases, reversing the interval
coordinate for the opposite case. If the orbit never exits, strict
increase contradicts recurrence. Any exit is to the right.
Choose a value just above the initial Q where the scalar field is
strictly positive, below all Q values on the right endpoint and
above all Q values on the left endpoint. A return from outside
must first enter on the right since Z is a real coordinate.
Within the interval Q cannot cross the chosen level downwards,
so neither the left endpoint nor the initial neighborhood is
accessible. This again contradicts recurrence.

## The remaining arm is planar

Consequently $\sup Z\to0$. At a minimum of Z on each minimal
set the exact equation gives
\[
 B z=A(E-Z-h)+m(E-Z).
\]
Since both factors multiplying A and m are bounded below there,
$A+m\le C_0 B\min Z$.

Use the attracting graph of 177 on the rectangle
$\min Z\le Z\le\max Z,\ 0\le w\le R$. The graph construction
itself only required $A,m,B,k\to0$. Its derivative bounds before
using $A+m=O(Bk)$ are
\[
 z_Z\ge d w-O(Z+k+A+m),\quad
 c_w\ge d Z-O(A+m+k^2),\quad h_w=-k E/K+o(k).
\]
The terms in $A+m$ are now $O(BZ)$ on the whole rectangle.
Thus the divergence
$-A(1+h_Z)-Bz_Z-2m+Oh_w-Jc_w$
is still strictly negative, bounded above by a negative constant
times $k+Z$ for late members. As before the planar flow cannot
contain the required compact minimal set disjoint from equilibria,
by Poincaré--Bendixson and Green's theorem.

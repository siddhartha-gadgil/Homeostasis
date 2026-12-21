# Rare ADP binding with unrestricted release and removal association

**Theorem.** Use [04](04_execution_trace.md) with E,R for sensor
and regulator totals, b,k for transfer and removal association,
and I for transfer dissociation. Fix compact positive ranges for
$C,D,F,b,I,J,N,O,E,R$ and a positive lower bound for both $y_*,r_*$
at the positive equilibrium. For all sufficiently small $B>0$ there
is global convergence independently of $A,k>0$ and $m\ge0$. Use
the closed exception of 04. For growth bounded below by a positive
constant the free pool hypotheses can be omitted.

In particular one can normalize $E=1$ (replacing b,k by bE,kE)
and take $30\le R/E\le40$, $1/5\le(y_*+h_*)/R\le3/10$.
Then $y_*/E\ge5,\ r_*/E\ge20$. This covers the opposite end of
the nucleotide competition from [176](176_competition.md).
Phosphorylation before ADP binding in the undiluted competition
can be almost certain. The threshold on B is qualitative.
A small effective binding rate can reflect concentration or
association kinetics. The result does not require slow ADP release.

## Setup

Suppose failures with $B\to0$. Use compact invariant sets in the
prescribed interior classes disjoint from equilibrium by 04. Use
stars for equilibrium and pass to subsequences throughout. Set
\[
 X=a+h,\quad Z=E-X=z+t+p+c,\quad u=y+h,\quad w=R-u=r+c,
 \quad K=N+O,\quad s=\partial+m .
\]
Here t is ATP-bound EnvZ. We have
\[
 sX=Bz-Aa,\quad su=Jc-Oh,\quad sh=kay-Kh,\quad
 st=Cz-(D+F)t,\quad sp=Ft-bpr+Ic,\quad sc=bpr-(I+J)c.
\]
Growth stays bounded by [64](64_turnover.md).

We use a fixed-X subsystem on $(t,p,c,u)$ with
$z=E-X-t-p-c,\ r=R-u-c$ and $h=\min(u,X)$.
For $m=0$ or $X=0$, differences have the reaction coordinates
of [07](07_reaction_coordinates.md) with row 5 omitted:
\[
 \Delta z=U_4-U_1,\quad \Delta t=U_1-U_2,\quad
 \Delta p=U_2-U_3,\quad \Delta c=U_3-U_4,\quad
 \Delta u=U_4-U_6.
\]
Then $sU$ has rows
\[
 C\Delta z-D\Delta t,\quad F\Delta t,\quad
 b\bar r\Delta p+b\bar p(U_6-U_3)-I\Delta c,\quad
 J\Delta c,\quad O\gamma(U_4-U_6),
\]
where bars denote arithmetic means and $\gamma\in[0,1]$ is the
secant slope of the minimum. This is a row generator, so the
diameter contracts at least as $e^{-m\tau}$ over duration $\tau$.
For $m=0$ and $Z>0$ on any bounded physical past solution,
p has a positive minimum bound. Indeed at a zero, its balance
forces t and c zero, then the t balance forces z zero. At a right
endpoint use nonpositive left derivatives at zero. For an infimum
approached at minus infinity translate and take a compact limit.
Thus column 6 propagates to 3,4,1,2 by uniformly positive edges,
giving strict exponential contraction as in 07. Any such past
solution is stationary, by comparing with its time translates from
the infinite past. At a smooth stationary point the corresponding
linearization is Hurwitz by the same proof.

## Growth bounded away from zero

Here $X\le BE/m$ by comparison from the past. The four remaining
coordinates have bounded derivatives. On taking arbitrary time
translates the fixed-X system at $X=0$ therefore applies in the
limit, including to the limiting equilibrium. Its contraction
forces uniform approach to the equilibria on the chosen sets.
The limiting equilibrium has $z,r>0$ by the synthesis terms,
then $t,p,c,u>0$ successively. Hence y is uniformly positive
even without the free pool hypotheses. The a equation
\[
 a'=Bz+Kh-(A+m+ky)a
\]
then gives $ka=O(B)$ from the past. Subtract the equilibrium
in the two equations for $(a,h)$. With fixed binding coefficient
$ky_*$, the homogeneous matrix is Metzler with column sums
at most $-m$, and the forcing consists of $B\Delta z$ in the
first row and $ka\Delta y$ with opposite signs. Hence the two
deviations are $O(B)$ times the largest absolute deviation of any
species on the set. Dividing by this largest deviation and
translating to a maximizing point gives a nonzero bounded solution
of the limiting four-row linearization, impossible.

## Vanishing growth

Take $m\to0$. At equilibrium
\[
 F t_*=Jc_*+m(p_*+c_*),\quad Jc_*=Oh_*+mu_*,
 \quad br_*p_*=(I+J+m)c_*,\quad ka_*y_*=(K+m)h_* .
\]
If k tends to a finite positive limit, $a_*$ stays bounded below
(otherwise all sensor pools vanish). Hence $A\to0$ by $Aa_*\le BE$.
Now [07](07_reaction_coordinates.md) applies. We treat the two
singular limits separately.

## Fast binding of OmpR-P

Suppose $k\to\infty$. Then $a_*\to0$ and $h_*$ stays bounded
below by the equilibrium identities and the sensor total. Thus
$ka_*$ stays in a compact positive range, $A/k=O(B)$ and $m=O(B)$.
Set
\[
 f=CF/(D+F),\quad \alpha=f/B,\quad
 L=u+p+c+Ft/(D+F),\quad W=X-L/\alpha .
\]
Since $sL=fz-Oh$,
\[
 W'=-(A+O/\alpha)a+(O/\alpha-m)X+(m/\alpha)L .                \tag{1}
\]
In particular $W'\le C_0 B$ (here O is a rate).
Subtract the equilibrium relation in ratio form:
\[
 W'=-(A+O/\alpha)(a-a_*X/X_*)+(m/\alpha)(L-L_*X/X_*).          \tag{2}
\]

### At the largest W

Translate to a maximum on the compact invariant set.
The bound on $W'$ forces W, hence X, to approach a constant
on every fixed past interval. Also $\min(a,y)=O(k^{-1/2})$
uniformly by its almost everywhere differential inequality
$e'\le C_1-ke^2$ and comparison from the past. Hence
$h=\min(u,X)+o(1)$. The four bounded-derivative coordinates
therefore limit to a past solution of the fixed-X system.
If $Z=0$ the only such solution has $u=0$ by
$u'=-O\min(u,E)$, so $a=E$. This contradicts (2) at the
maximum since $a_*\to0$ and $m/(A\alpha+O)\to0$.
Thus $Z>0$ and the limiting past is stationary.

Equation (2) likewise gives $a\to0$ at the maximum, so in
the limit $h=X$. The stationary identities then give
\[
 c=OX/J,\quad t=OX/F,\quad z=OX/f,\qquad
 L=E+y-z-Dt/(D+F).
\]
The limiting equilibrium satisfies the same identities.
If $X=0$, then $c=t=z=0,\ p=E,\ r=0,\ y=R$.
This limiting boundary requires special care in (2).

For any $X>0$, $r>0$ and
\[
 E/X=1+O/J+O/F+O/f+\frac{(I+J)O}{bJr}.
\]
Thus r is strictly increasing with X and $y=R-r-c-X$
strictly decreasing. In particular $L/X$ decreases strictly
on the physical curve. At the maximum, if the limiting
$y>0$, then $ka\to KX/y$ by the scalar a equation on a fixed
past interval (divide its loss coefficient by k, using
$A/k\to0$). If $y=0$ and $X>0$, the same comparison gives
$ka\to\infty$ since the source tends to $KX>0$
and the loss divided by k tends to zero. For $X>0$ different
from the limiting $X_*$, the two terms of (2) thus have the
same strict sign when present, impossible.

If the limiting maximum gives $X=0$, then X tends uniformly to
zero on the sets. Every translate has the same limiting stationary
solution by the fixed-X argument, giving $y\to R$, $L\to E+R$
uniformly. Choose $y_0$ strictly between the limiting $y_*$ and R.
Put $\nu=\alpha(A+m)/(k y_0)$. Then
\[
 (\alpha W-\nu h)'=\nu k a(y-y_0)
           +(O-m\alpha-\nu(K+m))h+mL .
\]
At equilibrium this shows the coefficient of h is at least
$-mL_*/h_*$. Thus the derivative is strictly positive on the
entire set for late members, impossible. We have proved that the
maximizing states tend to their respective equilibria, including
in the coordinate $v=ka$.

### Uniform exclusion near equilibrium

Here are details ensuring that a vanishing slow eigenvalue does
not invalidate the conclusion. Use coordinates
$W,\ b_0=(t,p,c,u),\ v=ka$, recovering $X=W+L/\alpha$ and
$h=X-v/k$. Put
\[
 \epsilon=(A+O/\alpha)/k+m/\alpha\to0 .
\]
Take shrinking radii $\rho$ at least twice the sup norm distance
of the maximizing state from equilibrium in these coordinates.
Starting there, stop at first exit from the ball of radius $\rho$,
or else take a point of maximal distance on the forward omega
set of this start (positive distance by disjointness). In either
case a sequence of terminal segments can be chosen with terminal
norm one after division by the terminal distance, and prior norms
at most one. In the exit case the initial norm is at most $1/2$.
If exit occurs after bounded time, the fast block might have
initial amplification. Avoid this by taking $\rho$ tending to
zero with initial distance $o(\rho)$ instead. Indeed the equations
for W and $b_0$ have bounded local derivatives as functions of
the coordinates, and
\[
 v'=k\{Bz+KX-((A+m+K)/k+y)v\}
\]
has loss at least a fixed positive multiple of k near equilibrium.
Subtract the equilibrium and retain the extra negative feedback
from $y=u-X+v/k$. Scalar integration bounds the v deviation by
its initial modulus plus a fixed multiple of the running maximum
of the other deviations. Gronwall excludes bounded exit times.

For terminal segments it is useful to use a norm adapted to the
slow direction. We give the precise implementation. In the limit
the fixed-X equilibrium defines a smooth curve $b_0=b(X)$ near
$X_*$ by the Hurwitz property, with $v(X)=KX/y(X)$.
Use the max norm of $\Delta W$ and the other deviations multiplied
by one small fixed number so that for any scalar d the vector
$(d,b'(X_*)d,v'(X_*)d)$ has norm $|d|$, strictly larger than
the weighted fast part for $d\ne0$. Use this norm throughout
the preceding exit argument. Translate the normalized segments
to their terminal times. By (2) the W component has derivative
of order $\epsilon$, hence tends on past intervals to a constant d.
The four-row deviations have bounded derivatives after normalization.
The v equation gives uniform tracking of the linearized algebraic
relation $v=KX/y$ on each such interval, by integration from one
unit earlier against its exponentially decaying kernel.
Thus the four limiting components solve the fixed-X linearization
with constant parameter displacement d. Its only bounded past
solution is $b'(X_*)d$, so the last component is $v'(X_*)d$.
By choice of norm $|d|=1$ and at the actual terminal times
$\Delta W$ is the unique active component for late members.
Its signed derivative must be nonnegative there.

But (2) divided by the terminal distance and $\epsilon$ gives
in the limit
\[
 -\sigma(v'-v_*/X_*)d+(1-\sigma)(L'-L_*/X_*)d,
 \qquad \sigma=\lim\frac{A+O/\alpha}{k\epsilon}\in[0,1],
\]
with primes now along the limiting equilibrium curve.
Since $y'(X)<0$, $(v/X)'>0$ and $(L/X)'<0$ strictly, this has
sign opposite to d. This excludes the fast binding case.

## Weak binding of OmpR-P

Finally let $k\to0$. The stationary identities show
$h_*=O(k)$ and $Z_*=O(k+m)$ since $r_*$ is bounded below.
Thus $a_*\to E$ in the sense of vanishing difference, and
$Aa_*+mX_*=Bz_*$ yields $A+m=O(Bk)$.
On the invariant sets $h\le C_2 kX$ by integrating the h
equation from the past using $X'\ge-(A+m)X$.

Translate to arbitrary points. In the limit X is constant,
$h=0$ and $u'=Jc\ge0$. On the backward limit set c vanishes,
then $pr=0$. If $Z>0$ then p cannot vanish by its balance and
the t balance. Thus $u=R$ there, and monotonicity forces this
throughout. It follows $p=Z$ (the linear z,t chain with no input
decays), $r=0$. When $Z=0$ of course $p=0$.

In fact $Z\to0$ uniformly. Use the [04](04_execution_trace.md)
quantity
\[
 W_0=R-y+(1+\alpha)a+z+\tfrac D{D+F}t+(\alpha+\beta)h,
 \quad\beta=O/K,\quad
 W_0'=k\beta ay-A\alpha a+m(E+R-W_0).
\]
Here $E+R-W_0\ge-\alpha X$ and at equilibrium
\[
 \frac{(A+m)\alpha}{k\beta}=y_*+o(1)
\]
by $m/k=O(B)$, $m\alpha/k=O(1)$ and $h_*=O(k)$.
At a minimum of $W_0$ we thus have
$y\le (A+m)\alpha/(k\beta)+o(1)$ since $X/a=1+O(k)$.
But $W_0/\alpha=X+o(1)$, so if Z did not tend uniformly to
zero a subsequence of such minima would have positive limiting
Z and $y\to R$, contradicting the lower bound on $r_*$.

### Reduction to a plane

We detail the graph argument since the limiting equilibria need
not be isolated. The two coordinates are Z and w. The other
four are z,t,c,h, with $p=Z-z-t-c,\ r=w-c,\ y=R-w-h$.
The equations are
\[
\begin{aligned}
 Z'&=A(E-Z-h)-Bz+m(E-Z),& w'&=Oh-Jc+m(R-w),\\
 sz&=A(E-Z-h)-(B+C)z+Dt+Jc+mE,& st&=Cz-(D+F)t,\\
 sc&=b(Z-z-t-c)(w-c)-(I+J)c,& sh&=k(E-Z-h)(R-w-h)-Kh .
\end{aligned}
\]
There is a locally invariant graph $(z,t,c,h)=G(Z,w)$ on a
fixed rectangle about $Z=0,\ 0\le w\le R$, containing all the
chosen sets for late members. It has bounded derivatives through
order three including in the parameters near their limits.

To see this, take a small **fixed** scale $\nu>0$, divide
$Z,z,t,c,h$ by it and use parameters $A/\nu,m/\nu,k/\nu,B$.
First treat $\nu$ as a variable at zero with these parameters zero.
The two base coordinates $(Z/\nu,w)$ are frozen.
The fast subsystem is a stable affine system. Its z,t,p,c
chain at fixed total is the Markov cycle with rates $C,D,F,bw,I,J$,
with $p$ absorbing when $w=0$. There is a simple zero eigenvalue
and all other eigenvalues are strictly stable even there. The h
loss is K. Thus the stationary graph has uniform normal contraction,
including for w slightly negative by continuity.

For precision one can extend the base to a two-torus, replacing
the two base arguments on the right by smooth periodic functions
agreeing on a slightly smaller rectangle, with values in the
region of stability. Use a cutoff outside a bounded neighborhood
of the stationary graph in the fibers. The compact normally
hyperbolic invariant manifold persistence theorem applies
(see [Eldering](https://arxiv.org/abs/1204.1310) for the framework).
The base flow at zero is identity so the required finite orders
of normal domination hold. Parameters can be adjoined as frozen
base variables, using small smooth periodic extensions. Equivalently
use the graph transform at a fixed large time, contracting normally
with base derivative near identity. The resulting graph attracts
in a uniform tube, so any entire orbit staying there lies on it
by taking the initial time to minus infinity. Now fix small positive
$\nu$ and return to the original coordinates. The graphs still
contain $Z=z=t=c=h=0$ for $A=m=k=0$, all small B and all physical
w, since these are equilibria in the tube. The collapse proved
above puts the chosen sets in the tube, including as parameters
vary in a neighborhood of their limits.

### Divergence of the reduced flow

At $A=m=k=B=0$ the graph at $Z=0$ has
\[
 c_Z=\psi(w)=\frac{w}{L_0w+L_1},\qquad z_Z=(J/f)\psi(w),
\quad L_0=1+J/F+J/f,\quad L_1=(I+J)/b .
\]
Indeed its w derivative vanishes there, so the graph equation
to first order in Z is stationary in the four fast rows.
At $A=m=k=0$ and arbitrary small B the graph still contains
$w=0,\ z=t=c=h=0$ for small positive Z by the same equilibrium
argument. Consequently $z_Z(0,0)=0$, and $z_{Zw}(0,w)$ remains
uniformly positive since $\psi'$ is strictly positive.
It follows on shrinking physical rectangles that for some $d>0$
\[
 z_Z\ge d w-O(Z+k).
\]
For the estimate on $c_w$ differentiate the graph equation in k
at zero. At $Z=0,A=m=k=0$ the first
three fast rows get no direct k forcing. Their w derivatives
vanish, and the extra term from the base velocity $-Bz$
is a small perturbation of the invertible fast matrix.
Thus $c_k(0,w)=0$, also after w differentiation.
The h row gives $h_k(0,w)=E(R-w)/K$ in the same calculation
since $z_k=0$. At $k=0$ the graph has $h=0$ identically by
decoupled exponential decay (choose the extension preserving
this row). Taylor expansion therefore gives
\[
 c_w\ge d Z-O(A+m+k^2),\qquad h_w=-k E/K+o(k)
\]
using $c_{Zw}(0,w)>d$ for sufficiently small parameters, decreasing
d as necessary. All estimates are uniform on $0\le w\le R$ and
$0\le Z\le\sup Z$ on the chosen sets.

The divergence on the graph is
\[
 -A(1+h_Z)-Bz_Z-2m+Oh_w-Jc_w .
\]
It is strictly negative on these rectangles since $A+m=O(Bk)$,
$B\to0$ and the terms of orders $Z$ and k have strictly negative
coefficients. Any compact invariant set without equilibria in the
graph would contain a periodic orbit by Poincaré--Bendixson.
The rectangle also contains the interior of its projected simple
closed curve, so Green's theorem excludes that orbit. This proves
the theorem.

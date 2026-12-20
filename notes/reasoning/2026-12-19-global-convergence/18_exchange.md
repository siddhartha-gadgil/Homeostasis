# Slow exchange with unbounded complex and regulator capacities

Use [four-stage notation](15_four_stage.md), $m=0$, and a positive
equilibrium. Assume $a,z,t,p,c,y,d,i,n$ lie in compact subsets of the
positive orthant. Fix **only positive lower bounds** on h and r.
Then for all sufficiently small q global convergence holds within
the class except at the stationary boundary point. In particular the
required smallness of q is uniform over these two unbounded directions.
Unlike the [first slow exchange result](07_reaction_coordinates.md)
this theorem lets the rates of the other reactions degenerate through
their dependence on r and h.

Argue by contradiction with $q\to0$ and use subsequences with limits
of each parameter in the extended positive line. If both h and r
diverge, apply the [periodic-orbit proof](17_periodic.md). If both are
bounded, rescale time by the flux as before. Then all rates except
the two exchange rates lie in compact positive ranges and the exchange
rates in that time scale are $q/a,q/z$. Apply the first slow exchange
result. We treat the two remaining cases on compact interior omega
sets disjoint from equilibrium. When using limiting equations, keep the
same symbols for finite parameter limits.

## Large free regulator, bounded complex

Suppose $r\to\infty$ with h bounded. The enzyme total bounds
$A_1,Z,T,P,C_1,H$ uniformly. The totals give $R\le1+O(1/r)$.
The tracking proof in the [two-dimensional argument](17_periodic.md)
gives $Z,C_1=\phi(x,R)+o(1)$, meaning both differences vanish
uniformly. Also $T=\phi+o(1)$, $P=x/(p+(z+t+c)R)+o(1)$.
Indeed $x'=O(q)$, $R'=O(1/r)$ and the four-state generator contracts
on zero-sum vectors even at $R=0$.

At a maximum of x the inequality from the shifted weight in the
[four-stage proof](15_four_stage.md) gives $rR\ge r-a-z-t-p$.
Thus $R\to1$ there. Let the maximum tend to $\xi$. If $\xi>0$,
$A_1=Z\to \xi/l$ there, $l=z+t+p+c$. The bound on $A_1Y$
from [tracking](16_tracking.md) bounds Y at this point.
Translation to this maximum and compactness on every finite time
interval give a complete limiting trajectory with $x=\xi$,
$Z=T=P=C_1=\xi/l$. Indeed $Y'$ is uniformly bounded and the
two slowly changing coordinates freeze. Its earlier history satisfies
\[
 \int_{-L}^0 A_1\,dt\ge L\xi/l,\qquad
 \int_{-L}^0 H\,dt\ge L\xi/l-(yY+hH)(0).
\]
The first inequality follows by integrating $x'=q(A_1-Z)$ before
taking limits, the second from $(yY+hH)'=C_1-H$. The enzyme total
$a A_1+hH=E-\xi$ implies $\xi\le l$ by letting $L\to\infty$.
This bound also holds if $\xi=0$.

Now Y stays uniformly bounded. Otherwise maximize $yY+hH$.
At this point $C_1=H$, $Y\to\infty$ and $A_1\to0$.
Since $x\le l+o(1)$ the enzyme total gives $H\ge1+a/h-o(1)$,
whereas $C_1\le1+o(1)$ by the tracking formula. This is impossible.
Thus $R\to1$ uniformly. Repeat the translation at a minimum of x,
now with limiting value $\xi_0$. The first inequality reverses
with $\xi_0$ in place of $\xi$, and the mean of H tends to
$\xi_0/l$ since Y is bounded. Thus $\xi_0\ge l$.

Every complete limiting orbit now has $x=l$ and $Z=T=P=C_1=1$.
Put $v=a(A_1-1)$, $w=v-y(Y-1)$. Then
\[
 w'=-v/h,\qquad
 v'=(1+n)(w/y-(1/h+1/y+Y/a)v).
\]
The function $v^2/2+(1+n)hw^2/(2y)$ decreases with derivative
$-(1+n)(1/h+1/y+Y/a)v^2$. On the backward limit set v and then w
vanish, so the whole orbit is stationary. This proves uniform collapse.

To justify the last local step, use coordinates x, the first three
entries of the active vector b, and $v,w$. The omitted entry is
determined by x. On bounded sets the fields converge in first
derivatives, using the totals to eliminate R. At the limit $x'=0$,
the fixed-x active linearization is stable by the four-state generator
estimate and independent of v,w, and the two remaining directions
are stable by the displayed two-dimensional matrix. Thus there is
one simple zero and a stable complement. The
[near-threshold graph argument](04_execution_trace.md) applies verbatim:
the projected coordinate has Lipschitz inverse on the collapsing
sets and both extrema are equilibria, contradicting failure.

## Large complex, bounded free regulator

Let $h\to\infty$ with r in a compact positive range. We again have
$x=O(1)$. In the [active-pool proof](15_four_stage.md) use the
short-interval improvement of [tracking](16_tracking.md). On the
hypothetical sequence $M\to\infty$, when $pP\ge M/2$ the lower bound
$rR\ge r-O(1)+pP-K(1+M)|t_{\rm time}|$ still gives $R\ge1/2$
on a sufficiently short interval. In the final long interval of that
proof use $rR\ge r-O(1)+a A_1-yY$ from the totals. There $A_1\ge\kappa M/2$
while the integral of Y is $o(b)$ on the interval of duration b,
so again $R\ge1/2$ except on a set of length $o(b)$. This proves the
claimed bound. Consequently $A_1=O(1/\sqrt q)$, $A_1Y=O(1)$,
$H=O(1)$, $x'=O(\sqrt q)$ and $U=rR+c C_1$ has bounded derivative
$H-C_1$. Since r is bounded below, R has bounded variation over each
unit interval in the sense that its oscillation there is bounded.
As in the periodic-orbit proof, integration of the P equation during
the preceding unit interval gives $RP=O(1)$.

Translate to a minimum of x with limiting value $\xi$. At this point
$A_1=Z$ is bounded and the regulator identity
\[
 r(R-1)=a(A_1-1)+z(Z-1)+t(T-1)+p(P-1)-y(Y-1)
\]
bounds R and Y. All these coordinates are then bounded on each
fixed time interval by the derivative bounds. Extract a complete
limiting trajectory, possibly unbounded at infinite times, with
$x=\xi$, $H=1$. Use ordinary averages on $[-L,0]$, writing them with
angle brackets. As $L\to\infty$,
\[
 \langle A_1\rangle\le\langle Z\rangle,\quad
 \langle Z\rangle=\langle T\rangle+o(1)=\langle C_1\rangle+o(1),
 \qquad \langle C_1\rangle\ge1-o(1).
\]
These follow by the minimum property before taking limits, the T
and $pP+cC_1$ equations, and $U'=1-C_1$, $U\ge0$.
It follows that $\xi\ge z+t+c$. Equality would force
$\langle P\rangle\to0$. But $\langle R\rangle$ stays bounded by
the regulator identity and the bound on $\langle A_1\rangle$.
Splitting at $R=K$ gives
$\langle RP\rangle\le K\langle P\rangle+O(1/K)$ by the uniform
product bound. This contradicts $\langle RP\rangle\ge1-o(1)$
from the $C_1$ equation. Thus $\xi>z+t+c$.

If R were unbounded on the sequence, translate instead to a maximum
of U tending to infinity. Then $R\to\infty$ uniformly on bounded
time intervals and $P\to0$. Extract a complete limiting orbit in
$Z,T,C_1$ using their uniform derivative bounds. Its active mass
is constant and $(c C_1)'=T-C_1$ by the equation for $pP+cC_1$.
With the Z,T equations at $D=0$ this is a closed irreducible
three-state Markov system, so $Z=T=C_1$ are constant. At the maximum
$C_1=H\le1+o(1)$ by the enzyme total. Thus the limiting active mass
is at most $z+t+c$, contradicting the strict lower bound.
Now R is bounded, so the regulator identity and $A_1Y=O(1)$ bound
both $A_1$ and Y. Thus $H\to1$ uniformly.

In fact P is uniformly positive. If not, translate to a point with
limiting $P=0$. In the limiting equations $pP'=T+i C_1-(1+i)PR$,
so T vanishes and then Z vanishes at that point. The Z equation
forces $C_1=0$, contradicting the positive lower bound on x.

Finally use the [reaction-coordinate proof](07_reaction_coordinates.md).
All entries of its generator are uniformly bounded in flux time,
although the total enzyme and regulator concentrations diverge.
The path from node 6 to node 3 has uniformly positive rate by
the lower bound on P. From 3 one reaches 4 and then 1 and 2.
To reach 5 use $6\to5$ when Y is bounded below, or $4\to5$ when
$A_1$ is bounded below. The needed alternative holds in integral
form over any fixed interval since $A_1+Y$ is bounded below by
the minimum argument of the periodic-orbit proof. More explicitly,
give the path to 4 the first third of the interval and use the
integral of either variable edge over the middle third, then the
constant edges as needed. Rate constants in flux time on those edges
are positive uniform multiples of the indicated ratios. This provides
a uniform positive common column and hence uniform mixing. In the
scalar feedback estimate replace the crude bound on free output by
the just proved uniform bound on Y times y. The exchange rates
$q/a,q/z$ tend to zero, so that test applies, a contradiction.

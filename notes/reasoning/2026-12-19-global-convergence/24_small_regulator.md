# Removing the lower bound on free regulator

Use [equilibrium amounts](15_four_stage.md), with $a,z,t,p,c,y,d,i,n$
in compact positive ranges. The following convergence results hold
with **no restriction on $r>0$** apart from positivity.

* In the closed model q sufficiently small suffices, uniformly in h
  bounded below by any fixed positive number.
* In the closed model h sufficiently large suffices, uniformly in
  every $q>0$.
* For [balanced growth](21_growth_filter.md), h sufficiently large
  suffices uniformly in every q above a fixed positive lower bound
  and in all admissible dilutions.

As before exclude only the stationary boundary start at zero dilution
in the class of the positive equilibrium. In a sequence of failures
we need only handle $r\to0$, by [slow exchange](18_exchange.md),
[the nonlinear stage](20_nonlinear_filter.md) and the growth result.
The difficulty is that the association rate for phosphotransfer can
diverge. We use two different arguments for this fast reaction.

## Closed model with slow exchange

For unbounded h pass to a subsequence with $h\to\infty$ and
use the [bounded free regulator theorem](25_bounded_free.md) below.
That case needs a different mixing argument because the rate from
5 to 6 can tend to zero. Here take $q\to0$ with h bounded above
and below. Write $A_1,Z,T,P,R,C_1,Y,H$
for the ratios, $x=zZ+tT+pP+cC_1$, $E=a+z+t+p+c+h$, $M=\max x$.
All enzyme ratios are bounded by the enzyme total.
Since $yY\le O(1)+a A_1$ by the totals, Y is bounded too.

We claim $A_1$ is bounded away from zero. At any minimum tending
to zero, its equation implies $H\to0$. This forces $E-M\to0$.
Translate to a maximum of x. There $A_1=Z\to0$ and $x'=O(q)$
uniformly. As in the short interval estimate, the Z equation forces
$Z=o(1)$ on each preceding bounded interval and $\int C_1=o(1)$
there. The T filter gives $T=o(1)$ too. Thus $pP\ge E/2$ except
on a set of length tending to zero. In this bounded case we need
the more precise [shifted weight](15_four_stage.md) estimate
\[
 rR\ge r-a-z-t-p+pP-(1/q+\beta)(M-x).
\]
On a sufficiently short fixed final interval $(1/q+\beta)(M-x)$
is less than half the uniform lower bound on $c+h$. Outside a set
of vanishing length we have $pP=E-o(1)$ there, hence $rR$ is
bounded below. This contradicts the $C_1$ equation integrated between
points in the first and last thirds with $C_1=o(1)$, since the integral
of PR diverges.

Apply the [reaction-coordinate test](07_reaction_coordinates.md)
in flux time. In its row generator, row 3 may have unbounded incoming
rates from 2 and 6. Row 5 may have an unbounded incoming rate from 4,
which is bounded below by the result for $A_1$. All other rates are
bounded, with uniform positive lower bounds on the edges from 4 to 1,
1 to 2, 5 to 6 and 4 to 3. These statements hold for pairs of
trajectories too. A uniform common column follows directly. Start
the linear evolution at the fourth basis vector on a unit interval.
Entry 4 stays uniformly positive by its bounded loss rate. On the
second quarter and thereafter entries 1 and 5 are uniformly positive.
For 5 use scalar comparison with input $\lambda(t)\kappa$ and loss
$\lambda(t)+K$ where $\lambda(t)$ is the rate from 4, bounded below,
and $\kappa$ bounds entry 4 below. The comparison solution from
zero with the constant lower rate stays below $\kappa$, so is a
subsolution for every larger rate. On the last half entries 2 and 6
are then uniformly positive. Finally all inputs to 3 are uniformly
positive in value and their total rate is bounded below, giving a
positive entry 3 at the end. This proves uniform mixing. In the test
the forcing coefficient is bounded because Y is bounded, while the
exchange rates are $q/a,q/z$. The test thus excludes the failures.


## Large h with q bounded below, including dilution

Use all notation and the first two bounds of the
[growth proof](21_growth_filter.md). Those bounds use no lower bound
on r. Thus $A_1,Z,T,P,C_1,Y,rR$ are uniformly bounded and $H\to1$
uniformly. We also have positive lower bounds for $A_1,Z,T$.
In fact if $m_A,m_Z$ are the minima of $A_1,Z$, their equations give
\[
 (q+K)m_A\ge q m_Z+\kappa,\qquad
 (q+K)m_Z\ge q m_A,
\]
with fixed $K,\kappa>0$ by $nH\ge\kappa$. Substitution gives the
first two bounds and the T filter gives the third.

Define a net flux B and two inputs
\[
 B=(1+i+\mu c)U-(i+\mu c)C_1,\quad U=PR,\quad
 T_b=T+\mu((p+c)T-pP-cC_1),\quad
 H_b=1+g(H-1)-\mu(r(R-1)+c(C_1-1)).
\]
The equations give exactly
\[
 pP'=T_b-B,\quad rR'=H_b-B,\quad cC_1'=B-C_1,\qquad
 U'=(R/p)(T_b-B)+(P/r)(H_b-B).
\]
Both inputs lie between fixed positive constants for late members.
At extrema of U, B lies between them, giving positive lower and
upper bounds on U. In particular
\[
 \lambda=(1+i+\mu c)(R/p+P/r)\ge \kappa/\sqrt r .
\]

Use normalized averages as in the growth proof. The norms of the
deviations of $A_1,Z,T,P,C_1$ are bounded by definition, hence also
those of Y and $rR$ (deviation from r), by the Y equation and the
totals. The norm of $H-1$ is $O(1/h)$. Thus
$\|T_b-T\|+\|H_b-1\|=o(1)$. The equations give
\[
 \|T_b'\|+\|H_b'\|+\|C_1'\|\le K(1+\|B-1\|),
\]
using the T equation and the H equation, which contains no q.
Let $B_*$ be B clipped to the interval with endpoints $T_b,H_b$.
Differentiate B. The contribution of $U'$ times $1+i+\mu c$
is $\lambda$ times a convex combination of the two inputs minus
$\lambda B$. Thus on either side of the interval the signed distance
is damped at rate at least $\kappa/\sqrt r$. More precisely, multiply
by $B-B_*$ and average, using the derivative of half the squared
distance to the moving interval. The moving endpoints cost at most
$|B-B_*|(|T_b'|+|H_b'|)$ pointwise. These Lipschitz chain rules
hold almost everywhere along trajectories, and the averaged derivative
vanishes by invariance and integration over a unit time interval.
It follows that
\[
 \|B-B_*\|\le K\sqrt r(1+\|B-1\|).
\]
Since $\|B_*-1\|=O(1)$ this proves $\|B-1\|=O(1)$ and
$\|B-B_*\|=o(1)$.

Clip instead to the interval with endpoints T and one. The replacement
still costs $o(1)$ in norm. Thus for any fixed nondecreasing Lipschitz
function G vanishing at one,
\[
                 [(T-B)G(B)]\ge-o(1).
\]
Indeed the product for the clipped value is pointwise nonnegative.
Now use the [chain proof](20_nonlinear_filter.md) with the list
$C_1+D,Z,T,B,C_1$ in place of $C_1+D,Z,T,U,C_1$, since
$[(B-C_1)G(C_1)]=0$ exactly. All functions used there extend
monotonically and with bounded Lipschitz constant to negative B.
The argument in the growth proof gives vanishing deviations of
$Z,T,B,C_1,A_1,Y$, hence also U by the definition of B.
Finally $r(R-1)=p(P-1)+o(1)$ in norm by the totals. Therefore
$r(U-1)=(rR+p)(P-1)+o(1)$ forces vanishing P deviation as well.
This contradicts normalization and completes all three assertions.

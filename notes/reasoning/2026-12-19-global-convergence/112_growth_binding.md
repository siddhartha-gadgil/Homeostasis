# Two explicit tests using growth and transfer binding

**Theorem.** In [physical notation](04_execution_trace.md), normalize
$A=B=C=D=F=N=O=1$ and take $0<J\le1$. Use the closed convention
of 04. At positive growth or above the closed threshold let $p_*$
be the equilibrium concentration of free phosphorylated EnvZ.
There is global convergence whenever either
\[
                   m\ge1/8,\qquad
             \text{or}\qquad I+bp_*+m/2\ge1 .
\]
All other rates and both protein totals are unrestricted.
In physical units divide the three rates $m,I,bp_*$ by F.

For $J=1$ the first bound reduces the sufficient dilution rate
from $1/2$ in [65](65_catalytic.md) to $1/8$ at these rates.
The second identifies a contribution from the actual availability
of phosphorylated sensor. In the free regulator equation,
association removes regulator with coefficient $bp_*$ at equilibrium.
In the transfer complex equation written at fixed total unphosphorylated
regulator $r+c$ and fixed p, the same coefficient adds to the loss
from dissociation. Thus the test can apply even with little dissociation
and slow growth. It requires an equilibrium quantity, available from
the scalar reduction.

## Two exact inclusions

Use the deviations and matrices of [111](111_slow_growth.md).
Write $M_{J,L}$ for $M_J$ there with the terms $-2a$ in the first
row and $a$ in the fourth replaced by $-(1+L)a$ and $La$.
Use $L=ky_*$, so $0\le L\le1$ by the balances of
[58](58_polytope.md). Here expand the transfer term in the other
order, giving exactly
\[
 T=M_{J,L}+b\hat r P+bp_* Q+k\hat a H+IU-m\,\mathrm{Id}.
\]
The hats denote actual concentrations.

The [checker](computations/verify_growth_binding.py) verifies two
full-dimensional symmetric convex hulls. Both are preserved by
$\mathrm{Id}+G$ for $G=P,Q,H,U$. The additional checks are as follows.

* For [216 opposite pairs](computations/binding_growth.json)
  check $\mathrm{Id}+(8/100)(M_{J,L}-\mathrm{Id}/8)$.
* For [30 opposite pairs](computations/binding_mix.json)
  check $\mathrm{Id}+(M_{J,L}+G)/100$ for
  $G=-2\,\mathrm{Id},U,Q$.

Testing $J,L\in\{0,1\}$ suffices by affinity. The supplied supports
give exact rational representations of the 1430 and 310 distinct
nonzero images, respectively. As in 111 the initial coordinate
vectors had absolute W weight six. For the second ball we also
used $(1/4,0,-1/4,1/2,0,19/4)$ of the same weight, to include a
direction near the free regulator axis with negative ATP-bound
deviation. Euler steps of length $2/5$ and closure under the four
resets gave the lists after pruning and common scaling.

For the first test use the first norm, splitting off any excess
scalar loss. For the second choose weights summing to one bounded
respectively by $m/2,I,bp_*$ and take the corresponding convex
combination of the three base generators. The remaining terms are
nonnegative multiples of reset generators and scalar loss.
In either case $\mathrm{Id}+\delta T$ is nonexpanding for
sufficiently small positive $\delta$ at each point.

## Equality cases

At a positive maximum of the deviation norm on a compact interior
omega set the face argument of 58 would give a nontrivial kernel
of the frozen T. It suffices to check $0\le m\le1/8$ since for
larger m the first norm contracts strictly.

Write $d=2+m-1/(2+m)$, so $3/2\le d<2$. In a kernel vector
\[
 z=(1+m)a+mh,\quad t=z/(2+m),\quad
 Jc=dz-a=(1+m)h+my,\quad (2+m)h=La+k\hat a y .
\]
Consequently
\[
 (1+m-md)h+my=(d(1+m)-1)a .
\]
The coefficient of h is positive, at most one. Substituting the
last h equation gives a strictly positive coefficient of y on
the left, while the remaining coefficient of a on the right is
nonnegative since $d(1+m)-1\ge1/2\ge L/(2+m)$.
Thus if a is zero every entry vanishes. Otherwise take $a>0$ by
sign reversal. Then $y\ge0$, $h,z,t,c>0$ and $p,r<0$ by the
totals. This contradicts
$b\hat r p+bp_*r=(I+J+m)c$. This completes both tests.

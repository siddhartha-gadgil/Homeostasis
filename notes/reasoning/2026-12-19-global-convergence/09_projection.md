# A nonlinear projection test for high regulator abundance and slow growth

This sufficient condition uses an inverse of the binding law along lines
in the positive quadrant. It applies when the regulator total is sufficiently
large and dilution sufficiently small, with both bounds uniform in the other
variable. Fix positive rates and enzyme total E. Use the rate notation of
[the boundary proof](04_execution_trace.md).

## Test

Determine positive limiting concentrations $a,z,t,c,h,y$ and a flux f by
\[
 Bz=Aa,\quad Cz=(D+F)t,\quad Ft=Jc=Oh=f,\quad
 kay=(N+O)h,\qquad a+z+t+c+h=E .
\]
These letters are constants in this note, with $y=s$. Put
\[
 q=Aa/f,\quad n=N/O,\quad d=Dt/f,\quad
 l=z+t+c,\quad K=a+l^2/z,\qquad B_0=3/4+2/(3q).
\]
For any $0<\kappa<1+n$ put $\rho=1-\kappa/(1+n)$. The test is
\[
 4\kappa\sqrt{\rho a/y}>
  1+(\kappa-1)^2 K/h+\rho^2/B_0 .
\]
Then there are $R_0,m_0>0$ such that for $I_R\ge R_0$ and $0\le m\le m_0$
all trajectories converge to the positive equilibrium, with only the
usual stationary boundary exception at zero dilution. In particular
for any fixed rates this works for every sufficiently large fixed E.
Indeed $a,z,t,c,h$ scale with E, y is fixed, and the right side stays
constant. The bounds on regulator total and dilution can depend on E.

## Projection identity

For positive ratios $1+U,1+Y$, put
\[
 V=(1+U)(1+Y)-1,\qquad w=yY-\rho aU,\qquad \lambda=\rho a/y.
\]
There is a unique positive b solving $b(w/y+1-\lambda+\lambda b)=1$.
It is smooth in w. With $v=1+U-b$ we have
\[
 V=v(1+Y+\lambda b),\qquad vV\ge\sqrt{\lambda}\,v^2.
\]
Indeed the parenthesis is at least $\lambda b$ and also equals
$1/b+\lambda(1+U)$. Under invariant averaging along a bounded orbit,
$\langle U,w'\rangle=\langle v,w'\rangle$ by integrating the derivative
of a primitive of $b(w)-1$. If $w'=L-\kappa V$ then completing the square
gives $4\kappa\sqrt{\lambda}\langle U,w'\rangle\le\|L\|^2$.
Primes can use any fixed time unit, and inner products denote time
averages of products. The inequality is also valid after dividing
both sides by the same positive constant.

## Reduction to limiting identities

If the conclusion fails, take failures along $I_R\to\infty$, $m\to0$.
Use complete trajectories in the compact interior omega sets, disjoint
from equilibrium by the [local stability theorem](../2026-12-19-growth-stability/05_final_manuscript.md).
Take invariant averages there, for instance limits of time averages
along subsequences, using compactness. These integrate total derivatives
to zero. The free output is uniformly bounded on these sets and at
equilibrium by the positive V weight of [the logarithm argument](06_logarithm.md),
which is distinct from the V used here. Indeed that weight is
$s-y_{\rm free}$ plus a bounded linear combination of enzyme species.
Thus free r tends uniformly to infinity. The p equation gives
$p=O(1/I_R)$ by comparison from the past. The positive equilibrium converges
in the six listed species to the limiting values above by taking limits
in the balances of $a+h,t,p+c,y+h,h$ and the enzyme total. In the limit
a cannot vanish, since the other four enzyme concentrations would then
also vanish.

Use U, Z, T, P, H, Y for **relative deviations** in the six species
$a,z,t,c,h,y$, each normalized by its own actual positive equilibrium.
In particular P denotes the relative deviation of c. Divide all averaged
inner products by the sum of the six mean squares, positive by the two
totals and disjointness. All norms below use these rescaled averages.
The six unscaled variables are uniformly bounded pointwise. Write
$\simeq$ for equality with error tending to zero in this norm (or absolute
value for scalars). Free r has absolute deviation of bounded norm by the
regulator total. Free p has absolute deviation of vanishing norm, since
\[
 (\delta p)'_{\rm physical}=-(br+m)\delta p-bp_*\delta r+F\delta t+I\delta c.
\]
Multiply by $\delta p$ and average, using $r\to\infty$ uniformly.

Use time f times physical time. Write $D_1=q(U-Z)$ and $G=aU+zZ+tT+cP$.
By the two totals and the equations, subtracting equilibrium first,
\[
 hH\simeq-G,\quad
 zZ'\simeq D_1+P-Z+d(T-Z),\quad tT'\simeq(1+d)(Z-T),
\]
\[
 aU'\simeq-D_1+(1+n)(H-V),\qquad
 yY'\simeq P+nH-(1+n)V .
\]
The exact equation for the absolute deviation of $p+c$ in the new time
is $(\delta p+\delta c)'=(F\delta t-J\delta c-m(\delta p+\delta c))/f$.
Consequently $P$ may be replaced to vanishing error by the stable linear
filter $cP'=T-P$. More precisely, first replace T by the bounded
solution of $uT'=Z-T$ for $u=t/(1+d)$, then use that T to filter P.
The errors are small by multiplying the scalar equations for the errors
by those errors and averaging, comparing the second filter with
$(\delta p+\delta c)/c$. The filters are continuous functions of points
on each compact invariant set by integration from the past, uniqueness
of trajectories and the exponential tails. Use these filtered T and P
below. With $x=zZ+tT+cP$ we have $x'\simeq D_1$, and Z and its first
derivative have bounded norms. Thus P and its derivatives through order
three have bounded norms.

## Linear estimate

Put $j=c$, $K_1=z(u+j)+tj$, $K_2=zuj$. Direct substitution gives
\[
 Z=P+(u+j)P'+ujP'',\qquad
 D_1\simeq lP'+K_1P''+K_2P''' .
\]
Here $K_1\le l^2/3$ by $u\le t$ and the pairwise product inequality.
Also $K_1^2-2lK_2=z^2(u^2+j^2)+t^2j^2+2z(t-u)j^2\ge0$.
Integration by parts gives
\[
 \|D_1\|^2\ge l^2\|P'\|^2-o(1),\quad
 \langle D_1,P\rangle\simeq-K_1\|P'\|^2,\quad
 \langle Z,P\rangle=\|P\|^2-uj\|P'\|^2.
\]
Both filters contract the norm. The Z equation hence gives
$\langle Z,D_1\rangle\ge-o(1)$. Also
\[
 \langle U,x\rangle\simeq\langle Z,x\rangle
 =z\|Z\|^2+t\|T\|^2+c(\|P\|^2-uj\|P'\|^2)\ge z\|Z\|^2
\]
since $\|T\|^2=\|P\|^2+j^2\|P'\|^2$ and $t\ge u$.
Thus $S=\langle U,G\rangle\ge a\|U\|^2+z\|Z\|^2-o(1)$ and
$\|G\|^2\le KS+o(1)$ by Cauchy–Schwarz.

Now $w'\simeq P-H+D_1+(1-\rho)aU'$, so with $U=Z+D_1/q$
and $uj\le l^2/4$ the preceding bounds give
\[
 B_1=\langle U,w'\rangle\ge \|P\|^2+B_0\|D_1\|^2+S/h-o(1).
\]
On the other hand $w'+\kappa V\simeq P+(\kappa-1)H+\rho D_1$.
By Cauchy–Schwarz its squared norm is at most
$(1+(\kappa-1)^2K/h+\rho^2/B_0)B_1+o(1)$.
The projection identity and the strict test force $B_1\to0$.
All deviations except possibly Y then tend to zero in norm.
For Y multiply its equation by Y and average, using $V=Y+U(1+Y)$
and the pointwise uniform bound on Y. This forces $\|Y\|\to0$ as well,
contradicting the normalization.

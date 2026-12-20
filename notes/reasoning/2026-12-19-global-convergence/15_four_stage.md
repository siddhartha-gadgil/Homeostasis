# A four-stage estimate in a weakly damped regime

This result concerns the positive **closed** equilibrium. It permits a
nonvanishing amount of free phospho-EnvZ in the scaling where exchange
becomes slow relative to the phosphotransfer current. The argument
extends the [reciprocal estimate](10_reciprocal.md) by a fourth filter
stage. The rate parameters change with the equilibrium.

Use lower case $a,z,t,p,r,c,y,h$ for positive equilibrium amounts, not
rates. Use the common flux $f=Ft=Jc=Oh$ and dimensionless numbers
$q=Aa/f$, $d=Dt/f$, $i=Ic/f$ and $n=Nh/f$ with rate notation from the
[boundary proof](04_execution_trace.md). Assume $a,z,t,p,c,y$ stay in
a compact subset of the positive orthant and d,i,n stay bounded above.
Along any sequence with
\[
 q\to0,\quad h\to\infty,\quad
 qr\to\infty,
\]
global convergence holds for all sufficiently late members, with the
usual exception of the stationary boundary point. For example one may
use $h=q^{-2}$ and $r=q^{-2}$, keeping the six other equilibrium amounts
and d,i,n fixed. This is a sufficient condition. No necessity is claimed
for the separation between r and h.

## Normalization

On a hypothetical sequence of failures take invariant averages on
the compact interior omega sets disjoint from equilibrium. Write
$A_1,Z,T,P,R,C_1,Y,H$ for the eight ratios to equilibrium in the order
above. Use a tilde for subtraction of one. Divide the averages by
the sum of the mean squares of the deviations of $A_1,Z,T,P,C_1$.
The denominator cannot vanish: otherwise the support of the invariant
measure would have all five ratios one, then H one by conservation,
R one by the complex equation, and Y one by conservation.
Denote normalized averages by brackets and the resulting norm by
$\|\,\cdot\,\|$. Time is f times physical time.

Put $D=q(A_1-Z)$, $V=A_1Y$, $G=a\widetilde A_1+z\widetilde Z+
t\widetilde T+p\widetilde P+c\widetilde C_1$. The equations include
\[
\begin{aligned}
 h\widetilde H&=-G,\qquad
 a A_1'=-D+(1+n)(H-V),\qquad yY'=C_1+nH-(1+n)V,\\
 zZ'&=D+C_1-Z+d(T-Z),\qquad tT'=(1+d)(Z-T),\\
 pP'&=T+iC_1-(1+i)PR,\qquad cC_1'=(1+i)(PR-C_1).
\end{aligned}
\]

## Uniform bound on the active pool

We show that $x=zZ+tT+pP+cC_1$ is bounded pointwise on the sets,
independently of the growing totals. Let $M=\max x$, $B=\max A_1$,
and use K for uniform constants. Here $x'=D$ and $H$ is bounded
pointwise by the enzyme total divided by h. Thus
\[
 a A_1'\le K(1+qM),\qquad B\le K(M+\sqrt{M/q}).
\]
For the second assertion it suffices to consider $B\ge4M/z$.
Before a maximum, $A_1\ge B/2$ for at least a constant times
$B/(1+qM)$ time. Integrating $x'\ge qB/4$ there gives the bound.

By the [shifted weight](06_logarithm.md) with $\alpha=1/q$,
$\beta=1/(1+n)$ and $\tau=d/(1+d)$,
\[
 L=(1/q+\beta)(E-x)+(1-\beta)a A_1+zZ+\tau tT,
 \qquad L+y-yY\ge \min L
\]
on the set, using zero dilution. Substitution into the regulator
total gives
\[
 rR\ge r-a-z-t-p+\beta aA_1+(1-\tau)tT+pP-(1/q+\beta)(M-x).
\]

Suppose $M\to\infty$, and take time zero at its maximum.
Then $Z(0)=A_1(0)\ge\kappa M$ for a uniform $\kappa>0$.
Otherwise pass to $Z(0)=o(M)$. On $[-1,0]$, $x=M-o(M)$ since
$qB=o(M)$ and $x'\le qB$. The Z equation with nonnegative inputs
implies $Z=o(M)$ uniformly there and $\int_{-1}^0 C_1=o(M)$.
It also gives $T=o(M)$ uniformly by the T filter, using the same
bound on Z on every fixed longer interval and $T\le M/t$.
Consequently $pP\ge M/2$ outside a set of length tending to zero.
On a fixed sufficiently short final interval the last term in the
lower bound for $rR$ costs at most $K|t_{\rm time}|(M+1/q)$
by $x'\le qB$. Since $1/q=o(r)$, we have $R\ge1/2$ there
wherever $pP\ge M/2$. Integrating the $C_1$ equation from the
first half of this interval to the second half contradicts the
small integral of $C_1$.

Go backward from zero until $A_1$ first falls to $\kappa M/2$
or time $M/(2qB)$ has elapsed, whichever comes first. Call this
duration b. Then $b\to\infty$, $x\ge M/2$ and
$A_1\ge\kappa M/2$ throughout. Also $A_1(-b)\le K b(1+qM)$:
at a crossing this follows from the upper derivative bound and
at the time cutoff from the bound on $B^2$. Integrating the
$A_1$ equation gives
\[
 \int_{-b}^0 Y\le K b(1+qM)/M=o(b).
\]
Choose an endpoint in $[-b/4,0]$ with $Y\le1$. On the interval
from $-b$ to this endpoint the integral of $C_1$ is $o(Mb)$
by $(yY-aA_1)'=C_1-H+D$ and $D\ge-qM/z$.
The integrals of T and Z are then $o(Mb)$ by the equations for
$pP+cC_1$ and T, since endpoint terms are $O(M)$.
The $C_1$ equation gives $\int PR=o(Mb)$. Yet
$rR\ge r-a-z-t-p-yY$ by the two totals, so $R\ge1/2$
except on a set of length $o(b)$. Since $P\le M/p$, its integral
is $o(Mb)$ too. This contradicts $x\ge M/2$ and proves the bound.

In particular $A_1=O(q^{-1/2})$, $Y=O(1/q)$ by the L estimate,
and $\sup|R-1|=O(1/(qr))=o(1)$. These bounds are pointwise.
Also $\|\widetilde H\|=O(1/h)$ by the definition of G.


## A strict residual in the reciprocal inequality

Use $F_1(x)=\min(7x/6,\sqrt{x})$ on $x\ge0$, of Lipschitz constant
$7/6$. For an absolute $\delta>0$,
\[
 2x(F_1(x)-1)-(x-1)\ge\delta (x-1)^2/(1+\sqrt{x}).
\]
On the linear piece $7x^2/3-3x+1$ is strictly positive, and on the
other piece the left hand side is $(\sqrt x-1)^2(2\sqrt x+1)$.
Use the Y equation against $1/Y-1$ as in the reciprocal proof.
The pointwise contribution for B equal to $C_1$ or H satisfies
\[
 (1/Y-1)(B-V)\ge 2A_1(\sqrt B-1)-(B-1)-\widetilde A_1(V-1).
\]
On $C_1$ keep the strict residual using $F_1$. On H write the first two
terms as $\widetilde A_1\widetilde H-A_1(\sqrt H-1)^2$. Also
$(1+n)[\widetilde A_1(V-1)]=(1+n)[\widetilde A_1\widetilde H]-
[\widetilde A_1 D]$. Put $g(x)=F_1(x)-1$. Since $C_1$ is now uniformly bounded we obtain
for a fixed $\delta_1>0$
\[
 2[(A_1-C_1)g(C_1)]+[\widetilde A_1 D]+
 \delta_1\|\widetilde C_1\|^2
 \le -[\widetilde A_1 G]/h+n[A_1\widetilde H^2].
\]
As $A_1=O(h)$ the right side is $O(1/h)$. When $qh$ stays bounded
below the second term is $o(1/h)$ by the sharper pointwise bound
$A_1=O(q^{-1/2})$.

## The four stages

In the P and $C_1$ differential equations replace PR by P, retaining
T as input. Denote the bounded filtered outputs by $P_0,C_0$. The
matrix is uniformly stable since its determinant is $(1+i)/(pc)$
and its trace is negative and uniformly bounded away from zero.
These filters are positive with unit gain and the resulting signals
are continuous on the invariant set. Write s for differentiation,
$u=t/(1+d)$, $v=c/(1+i)$. Then
\[
 P_0=(1+vs)C_0,\qquad T=(1+(p+c)s+pvs^2)C_0,\qquad Z=(1+us)T .
\]
With $D_0=(zZ+tT+pP_0+cC_0)'$ we have $D_0-D=C_1-C_0$.
The following polynomial factorization is useful:
\[
 D_0=(l s+K s^2+M s^3+N s^4)C_0,\qquad
 1+l s+K s^2+M s^3+N s^4
 =(1+(z+t)s+zu s^2)(1+(p+c)s+pv s^2).
\]
Both quadratics have two negative real roots counting multiplicities.
Thus $l,K,M,N$ are elementary symmetric functions of four positive
numbers $b_j$, the time constants in the four factors $1+b_js$.
These numbers stay in a compact positive range.

Put $B_2=K^2-2lM$ and $B_3=M^2-2KN$. If $S_j$ denotes the j-th elementary
symmetric function of the four squares, then $B_2=S_2-2N\ge 2S_2/3$
by pairing complementary pairs, and $B_3=S_3$. In particular,
\[
 K\le3l^2/8,\qquad B_3\le l^2B_2/10,\qquad
 N^2\le l^2 B_3/64 .
\]
For the middle inequality $l^2 S_2\ge15 S_3$: for each triple,
three copies of its squared product come from the square terms in
$l^2$. Each of the three cross terms supplies at least four copies
by $2ab(a^2+b^2)c^2\ge4a^2 b^2 c^2$. These terms are disjoint for
distinct triples. The last bound follows from $\sum b_j^{-2}\ge64/l^2$.

Set $W=K C_0'+M C_0''+N C_0'''$. Integration by parts gives
\[
 \|D_0\|^2=l^2\|C_0'\|^2+B_2\|C_0''\|^2+B_3\|C_0'''\|^2+
 N^2\|C_0''''\|^2,
\]
\[
 \|W\|^2=K^2\|C_0'\|^2+B_3\|C_0''\|^2+N^2\|C_0'''\|^2
 \le (3l/8)^2\|D_0\|^2 .
\]
For $g_0=g(C_0)$, the chain rule and $D_0=l C_0'+W'$ give
\[
 [D_0g_0]\ge-(7/6)\|C_0'\|\|W\|\ge-(7/16)\|D_0\|^2 .
\]
One may use smooth Lipschitz approximations to $F_1$ in this step.
Also $[(Z-C_0)g_0]\ge -K_0\|D_0\|^2$ for a uniform constant $K_0$:
the first derivative term integrates to zero, and integrating the
second and third derivative terms once proves the bound. All the
integration identities follow by averaging total derivatives of
bounded signals. Finally $[\widetilde Z D_0]\ge0$ by the Z equation
with $D_0,C_0$ and contraction of the filters from Z to T and $C_0$.

## Controlling the free-regulator error

The normalized norm of $\widetilde Y$ is $O(1/q)$. Indeed multiplying
the Y equation by $\widetilde Y$ gives
$[A_1\widetilde Y^2]\le K_3\|\widetilde Y\|$ for a uniform constant.
On $A_1\ge1/2$ this controls the squared deviation. Elsewhere the
pointwise estimate gives $\widetilde Y^2\le O(q^{-2})\widetilde A_1^2$.
The regulator total now gives $\|\widetilde R\|=o(1)$.
The stable filter equations imply $\|P-P_0\|+\|C_1-C_0\|=o(1)$,
since $P\widetilde R$ has vanishing norm. The following finer estimates
are needed because D will be divided by q.

Write $B_*=(1+(p+c)s+pvs^2)^{-1}$ and $e=C_1-C_0$.
Substituting $P=(1+vs)C_1-P\widetilde R$ in the $pP+cC_1$
equation gives $e=p s B_*(P\widetilde R)$. Both $B_*$ and $sB_*$
are uniformly bounded filters in the averaged norm, by the positive
time constants above. The differentiated equations give
\[
 r R'= H-C_1-c C_1',\qquad
 \|P'\|+\|C_1'\|=O(\|D_0\|+\|(P\widetilde R)'\|).
\]
For the latter use the differentiated stable system for the differences
from $P_0,C_0$ and the derivative bounds on the filtered signals.
Since $\|D_0\|\le O(q)+\|e\|$ and $\|e\|\le O(\|(P\widetilde R)'\|)$,
the product rule, bounded P, $1/r=o(q)$ and $\sup|\widetilde R|=o(1)$
allow absorption. Thus
\[
 \|(P\widetilde R)'\|=o(q),\quad
 \|e\|+\|e'\|=o(q),\quad \|C_1'\|+\|D_0\|=O(q).
\]

For the term paired with $g_0$ we need more. Set $b_1=1-1/R$. Then
\[
 B_*(P\widetilde R)=b_1 C_0+o(q)
\]
in norm. Indeed $B_*-1$ is a bounded filter times differentiation,
and $P\widetilde R=b_1(C_1+vC_1')$ with $\sup|b_1|=o(1)$.
Hence $[e g_0]=-p[b_1 C_0 g_0']+o(q^2)$ by integration by parts.
Take a primitive of $xg'(x)$ vanishing at one. Its value on $C_0$
has norm $O(\|\widetilde C_0\|)$ since $C_0$ is pointwise bounded
by the positive filters. Integrate by parts again, using
$\|b_1'\|\le O(1/r)(\|\widetilde C_0\|+1/h+q)$.
This proves
\[
 |[e g_0]|/q\le
 o(1)\big(\|\widetilde C_0\|^2+h^{-2}+q^2\big)+o(q).
\]

## Contradiction

In the residual inequality replace $C_1$ by $C_0$ at cost $o(q)$.
Expand $A_1=Z+D/q$ and replace D by $D_0=D+e$ in the products.
The only term with cost potentially larger than $o(q)$ is the one
just estimated. Thus the left side is bounded below by
\[
 (1/(8q)-2K_0)\|D_0\|^2+
 (\delta_1-o(1))\|\widetilde C_0\|^2-o(q)-o(1/h).
\]
Comparison with $O(1/h)$ first gives $\|\widetilde C_0\|\to0$.
The derivative estimates and filter identities imply the same for
$\widetilde Z,\widetilde T,\widetilde P,\widetilde C_1$.
By normalization $[\widetilde A_1^2]\to1$, so
$[\widetilde A_1 G]=a+o(1)$ and $\|D_0\|/q\to1$.
If $qh$ stays bounded below, the sharper estimate on the right side
gives $-(a+o(1))/h$, a contradiction to the strictly positive term
of order q together with the stated error bounds.

Finally suppose $qh\to0$. Use the H contribution in the reciprocal
identity before applying its arithmetic-geometric mean estimate.
Since $hH'=(1+n)(V-H)$, exactly as in the
[positive filter argument](11_kernel.md),
\[
 [(1/Y-1)(H-V)]\ge -\frac{h}{a(1+n)}[D\log H].
\]
The identity uses only positivity on each compact set. If $H<1/2$,
then $G>h/2$, hence $A_1>Z$ for sufficiently late members by bounded x.
There $D\log H\le0$. Elsewhere $|\log H|\le2|G|/h$.
Thus $[D\log H]\le O(q/h)$. Keeping the $C_1$ contribution as before
gives
\[
 2[(A_1-C_1)g(C_1)]+\frac1{1+n}[\widetilde A_1D]
 +\delta_1\|\widetilde C_1\|^2\le -[\widetilde A_1 G]/h+O(q).
\]
The change in coefficient of $[\widetilde A_1D]$ costs only $O(q)$.
This time $q=o(1/h)$, so the same lower bound contradicts the
strictly negative term of order $1/h$. This exhausts subsequences.

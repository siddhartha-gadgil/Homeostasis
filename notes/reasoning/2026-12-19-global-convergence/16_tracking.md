# Allowing stronger variation of free regulator

The [four-stage theorem](15_four_stage.md) still holds under the weaker
hypotheses
\[
 q\to0,\quad h\to\infty,\quad r\sqrt q\to\infty,\quad rhq\to\infty .
\]
For example take $r=h=q^{-3/4}$. Retain all the notation,
normalization and compactness assumptions of that proof, except for
the growth conditions now replaced. Write $\epsilon=1/r$, $\nu=1/h$.
In this note K denotes a generic uniform bound.

## Pointwise bounds and tracking

The proof bounding the maximum M of x needs one change. In the short
interval argument at the maximum, instead of using $1/q=o(r)$, note
that $V=A_1Y=O(1+M)$ uniformly. Indeed
\[
 V'=(Y/a)(-D+(1+n)(H-V))+(A_1/y)(C_1+nH-(1+n)V).
\]
Both parentheses are strictly negative for V above a sufficiently
large multiple of $1+M$, since $-D\le qZ$, $H=O(1)$ and $C_1=O(M)$.
At a maximum this is impossible. Thus $|A_1'|\le K(1+M)$ by the
earlier B bound. Since $A_1(0)=Z(0)$ at the maximum of x, the cost
$(1/q+\beta)(M-x)$ is at most $K(1+M)$ times the time elapsed on the
preceding unit interval. This suffices in the contradiction with
$Z(0)=o(M)$ by taking a short enough fixed interval. The rest of the
proof bounding M is unchanged.

Consequently $A_1=O(1/\sqrt q)$ and the two totals imply
\[
 r\widetilde R=a\widetilde A_1+z\widetilde Z+
       t\widetilde T+p\widetilde P-y\widetilde Y .
\]
In particular $R\le1+o(1)$ pointwise and $Y=O(r)$. As before
$\|\widetilde Y\|=O(r)$ by multiplying the Y equation by
$\widetilde Y$. Thus $\|\widetilde R\|=O(1)$.

Define
\[
 b_0=(zZ,tT,pP,cC_1)^\top,\quad
 \phi(x,R)=\frac{xR}{p+(z+t+c)R}.
\]
The vector $b_0$ satisfies a time-dependent Markov equation with
additional forcing $(D,0,0,0)^\top$. At fixed R its stationary vector
of mass x is
\[
 b_*(x,R)=\frac{x}{p+(z+t+c)R}(zR,tR,p,cR)^\top.
\]
The generator contracts uniformly exponentially on zero-sum vectors:
all states reach the third by a path of uniformly positive rates,
including at $R=0$, and all rates are bounded. Use the common-column
argument of the [earlier proof](04_execution_trace.md) in column-vector
convention (a common positive third row). Write $B_1=b_0-b_*$.
The additional forcing in the $B_1$ equation is bounded by
$K(|D|+|R'|)$. The identity $rR'=H-C_1-c C_1'$ gives
$R'=O(\epsilon)$ pointwise and $D=O(\sqrt q)$ pointwise.
Hence $B_1=o(1)$ uniformly. In particular R is bounded away from zero.
Otherwise minimize $rR+c C_1$. There R tends to zero, $C_1=H$,
and $C_1=\phi+o(1)\to0$. The totals force Y to tend to infinity,
so the bound on V forces $A_1\to0$, giving $H\to1$ by the enzyme
total, a contradiction.

Let $d_1=\|\widetilde C_1\|$. The same contraction estimate in averaged
norm by integration from the past gives
\[
 \|B_1\|+\|b_0'\|\le K(q+\|R'\|)
        \le K'(q+\epsilon(d_1+\nu))=K' e_1 ,
\]
where the $O(\epsilon)\|C_1'\|$ term was absorbed.
This bounds $\|C_1-\phi\|$ and $\|Z-C_1\|$ as well.

## A sign from regulator conservation

Put $l_R=z+t+c+p/R$ and
$\Phi(x,R)=\int_{l_R}^x g(v/l_R)\,dv$ with g from the four-stage proof.
Then $\Phi_x=g(\phi)$ and $\Phi_R$ has the sign of $\phi-1$ with
magnitude between two positive constant multiples of $|\phi-1|$.
Indeed the lower endpoint contributes zero, and the differentiated
integrand is $g'(v/l_R)vp/(R^2l_R^2)$. On the bounded range the
one-sided slopes of g are bounded above and bounded below by a
positive constant. The integral is continuously differentiable,
including where its endpoint crosses the corner of g.
Since $x'=D$,
\[
 [Dg(\phi)]=-\epsilon[\Phi_R(H-C_1-c C_1')]
 \ge \epsilon\{\kappa d_1^2-K(\nu^2+e_1^2)\}
\]
for some $\kappa>0$, by writing the last parenthesis as $1-\phi$
plus errors. Thus
\[
 [(A_1-C_1)g(C_1)]\ge
 (\epsilon/q)\{\kappa d_1^2-K(\nu^2+e_1^2)\}-K e_1.
\]
Here expand $A_1=Z+D/q$ and use $\|D\|=O(q)$.
Inserting this into the strict residual inequality of the four-stage
proof, using $|[\widetilde A_1 D]|=O(q)$, gives
\[
 (1+\epsilon/q)d_1^2\le K(q+\nu).
\]
Indeed $\epsilon\nu^2/q=o(\nu)$ by hypothesis,
$\epsilon e_1^2/q=O(\epsilon q+\epsilon^3(d_1^2+\nu^2)/q)$,
and the error $O(\epsilon d_1)$ is absorbed at cost $O(\epsilon q)$.

We also have $\|\widetilde R\|\to0$. On the region $A_1\ge1/2$
use the displayed regulator total and
$[A_1\widetilde Y^2]\le K\|\widetilde Y\|=O(r)$.
On its complement one needs to exclude a large R deviation paired
with small $A_1$. In fact on the whole set $\|A_1\widetilde R\|=o(1)$
by the same total and
$[A_1^2\widetilde Y^2]\le O(r/\sqrt q)=o(r^2)$.
Furthermore
\[
 \|R'\|\le K\epsilon(d_1+\nu+q)=o(q)
\]
since $(\epsilon d_1/q)^2\le K\epsilon(q+\nu)/q$ and
$\epsilon\nu=o(q)$. Hence
$[(A_1-Z)\widetilde R^2]=-2[(x-l)\widetilde R R']/q=o(1)$
where $l=z+t+p+c$ and x is bounded. Since $\|\widetilde Z\|\to0$,
R is bounded pointwise and $\|\widetilde R\|=O(1)$, this proves
the assertion. It follows that $\|\widetilde P\|\to0$ from the
stationary vector estimate and the lower bound on R. Thus
$[\widetilde A_1^2]\to1$ and $[\widetilde A_1 G]=a+o(1)$.

If $qh\to0$, repeat the logarithmic H estimate at the end of the
four-stage proof. It gives the strict residual inequality with
right side $-(a+o(1))\nu+O(q)$. The same absorption as above gives a
lower bound $-O(q)-o(\nu)$ for the left side, a contradiction.

## Second-order estimate when qh stays bounded below

We have $\|\widetilde R D\|=o(q)$ by the bounds for $A_1\widetilde R$
and $\widetilde R$. Apply the stable zero-sum evolution to
$\widetilde R B_1$. The extra forcing consists of $R' B_1$ and
$\widetilde R$ times the earlier forcing. Its norm is $o(q)$, so
$\|\widetilde R B_1\|=o(q)$ and $\|\widetilde R P'\|=o(q)$ by the
Markov equation. Thus $\|(P\widetilde R)'\|=o(q)$.
The four-stage filter proof now gives $\|e\|+\|e'\|=o(q)$ with
$e=C_1-C_0$ as before. For $b_1=1-1/R$ it also gives
$B_*(P\widetilde R)=b_1 C_0+o(q)$ in norm: use
$\|b_1 C_1'\|=o(q)$ from the same estimate for $\widetilde R B_1$.

There is one change when integrating by parts. For
$\Psi(x)=\int_1^x v g'(v)\,dv$ we need only an upper bound on
\[
 [e g_0]/q=(p\epsilon/q)
       [\Psi(C_0)(H-C_1-cC_1')/R^2]+o(q).
\]
Since $\Psi(C_0)$ has the sign of $C_0-1$ and is bounded by a
constant times $|C_0-1|$, the term with $1-C_0$ controls a positive
multiple of $\|\widetilde C_0\|^2$ with negative sign. The other terms
cost at most $O((\epsilon/q)(\nu^2+q^2))=o(q)$ after absorption,
since $\nu=O(q)$. This proves the required upper bound $o(q)$.
In the residual inequality $D=D_0-e$ gives the term $-2[e g_0]/q$,
so this one-sided estimate suffices. As before $\|D_0\|/q\to1$
and the strict residual inequality contradicts the positive term
of order q.

# Two large equilibrium pools, uniformly in the exchange rates

The scalar inequality below, without its equality characterization,
is checked in Lean by [reciprocalScalar](lean/Filters.lean#L62).

Use the positive closed equilibrium parametrization of the
[four-stage proof](15_four_stage.md). Fix compact positive ranges
for $a,z,t,p,c,y,d,i,n$. Then for all sufficiently large h and r
there is global convergence in the class except at the stationary
boundary point, **uniformly for every $q>0$**. This allows arbitrary
relative rates of growth of the amounts of dephosphorylation complex
and free unphosphorylated regulator. No restriction is imposed on
the size of nucleotide exchange relative to the cycle current.

Along a sequence of failures with $h,r\to\infty$ the case $q\to0$
was handled in the [periodic-orbit proof](17_periodic.md). Pass
to $q\ge q_0>0$, possibly unbounded. Keep the notation, invariant
averages and normalization of the four-stage proof.

## Bounds on the set

Again $M=\max x$ is uniformly bounded, where $x=zZ+tT+pP+cC_1$.
Otherwise translate time to a maximum. The $A_1$ equation at a
maximum of $A_1$ gives $\max A_1=O(M+1)$, and the shifted-weight
bound gives $Y=O(M+1)$. Also $H=O(1)$. On $[-L,0]$,
\[
 a A_1+x\ge M-O(L),\qquad
 \int_{-L}^0 C_1=O(M+L+1)
\]
by $(aA_1+x)'=(1+n)(H-A_1Y)$ and
$(yY-aA_1-x)'=C_1-H$. The same integral estimate holds for T, Z,
$A_1$ and PR by the equations for $pP+cC_1$, T, x and $C_1$.
Take $L=\sqrt M$. Except on a set of relative length tending to zero,
$aA_1+zZ+tT+cC_1=o(M)$. There $M-x=o(M)$ and $pP\ge M-o(M)$.
The shifted-weight inequality
\[
 rR\ge r-a-z-t-p+pP-(1/q+\beta)(M-x)
\]
then gives $R\ge1/2$. This contradicts the integral estimate for PR.

Thus $A_1,Y,Z,T,P,C_1$ are uniformly bounded. Both pointwise and
in the normalized norm, $\widetilde H=O(1/h)$ and
$\widetilde R=O(1/r)$ by the totals and the Y norm estimate in
the four-stage proof. It follows that $P=P_0+o(1)$ and
$C_1=C_0+o(1)$ in norm by the stable filters there.

## A scalar inequality

Let $F(x)=\min(4x/3,\sqrt x)$ for nonnegative x and put
$\varphi(x)=x+1-2F(x)$. Write $u=z_1-1$, $v=x-1$ for $z_1,x\ge0$
and $s_-=\max(-s,0)$. Then
\[
 u^2-z_1\varphi(x)
 \ \ge\ \tfrac12(u^2-v^2)-\tfrac16(u-v)^2+
           \tfrac12(u_-^2-v_-^2).
\]
Equality occurs only at $(z_1,x)=(1,1),(3/2,0)$.
Near $(1,1)$ the difference bounds a positive multiple of $u^2+v^2$.

To check this, the difference is
\[
 a_1 u^2+b_1 v^2+(u-v)^2/6-(1+u)\varphi(x)
\]
where $a_1=1/2$ for $u\ge0$ and zero otherwise, and $b_1=1/2$
for $v\ge0$ and one otherwise. For $v\ge0$ write $k=\sqrt x-1$.
For $u\ge0$ the difference is
$2(u-v)^2/3+2ku-k^2$, with unconstrained minimum
$3k^2/2+2k^3$. For $u<0$ use $\varphi(x)\le v^2/4$.
When $1/3\le x<1$, $\varphi(x)\le v^2$. For $u<0$ this suffices.
For $u\ge0$ the lower bound is
$2u^2/3+v^2/6+u(-v/3-v^2)\ge (2u+v)^2/6$,
strict for $u>0$ and $-1<v<0$. Finally for $0\le x<1/3$ use
$\varphi(x)=1-5x/3$. For $u\ge0$ the unconstrained minimum is
$x^2/2$ at $u=1/2-x$. For $u<0$ the minimum on the closed half-line
is at zero and strictly positive. Near the origin in deviations,
$\varphi(x)/v^2\to1/4$, giving the local strict quadratic bound.

## Application to the filters

Use the reciprocal inequality of the four-stage proof with
$F$ in place of $F_1$, keeping its full scalar term. Since
$H-1$ tends to zero in norm, it gives
\[
 2[A_1(F(C_1)-1)]-[C_1-1]+[\widetilde A_1 D]\le o(1).
\]
In replacing $C_1$ by $C_0$, group the first two terms as
$2[\widetilde A_1(F(C_1)-1)]+[2F(C_1)-1-C_1]$.
The last function vanishes to second order at one and is Lipschitz
with derivative bounded by a constant times $|C_1-1|$ wherever
differentiable on the bounded range. Hence the replacement error
is $o(1)$ even with normalized averages.

Use $A_1=Z+D/q$, $D=D_0+o(1)$ and $\|D/q\|=O(1)$.
The inequality becomes
\[
 [\widetilde Z^2-Z\varphi(C_0)]+d[\widetilde Z(Z-T)]
 +q^{-1}\big(\|D_0\|^2+2[D_0(F(C_0)-1)]\big)\le o(1).
\]
Here $D_0=zZ'+Z-C_0+d(Z-T)$ and $[Z-C_0]=0$ by the filters.
The d term is nonnegative. The last parenthesis is nonnegative
by the four-stage derivative estimate using Lipschitz constant
$4/3$ in place of $7/6$, since $2(4/3)(3/8)=1$.

Apply the scalar inequality to $z_1=Z,x=C_0$. The last term on its
right has nonnegative average by Jensen, since $C_0$ is a positive
unit-mass convolution of Z. The remaining terms there have nonnegative
average as well. Indeed $Z=\prod_{j=1}^3(1+\tau_j s)C_0$ for three
positive time constants (factor the quadratic of the P filter).
Thus integration by parts gives
\[
 \|\widetilde Z\|^2-\|\widetilde C_0\|^2
   =\sum_{j=1}^3 e_j(\tau_1^2,\tau_2^2,\tau_3^2)
                      \|C_0^{(j)}\|^2
   \ge \tfrac13\|Z-C_0\|^2 ,
\]
where $e_j$ is the elementary symmetric function. For the inequality
use the telescoping sum of the three filter input-output differences:
their squared norms sum to the difference on the left, by the
single-filter identity. Cauchy–Schwarz gives the factor three.

Consequently the scalar gap and the Jensen gap separately tend to
zero in normalized average. Outside a fixed small neighborhood of
$(3/2,0)$ the scalar gap dominates $u^2+v^2$ up to a fixed positive
factor by compactness and the local bound. Inside that neighborhood
$u_-^2-v_-^2$ is strictly negative with a uniform gap. Its nonnegative
overall average forces the rescaled measure of this neighborhood
to tend to zero too. Hence $\|\widetilde Z\|+\|\widetilde C_0\|\to0$.
The filters give the same for T, P and $C_1$.

Finally $\|A_1'/q\|=O(1)$ by the $A_1$ equation,
$\|V-1\|=O(1)$ and $q\ge q_0$. Pair $D/q=A_1-Z$ with
$\widetilde A_1$ using the Z equation. The derivative term satisfies
$[\widetilde A_1 Z']/q=-[A_1'\widetilde Z]/q=o(1)$.
All other terms are $o(1)$ as well, so $\|\widetilde A_1\|\to0$,
contradicting normalization.

# Slow binding of free OmpR-P

For rates other than $k=k_8$ and for both totals in compact subsets of
their positive domains, global convergence holds at all sufficiently small
positive k, **uniformly for every dilution rate**. This includes the
undiluted case, where the limit is the boundary equilibrium because
$s=A\alpha/(k\beta)\to\infty$. At positive dilution every nonnegative
start converges to the positive equilibrium. The proof uses the opposite
binding reaction to the one used in the
[large-enzyme proof](12_large_enzyme.md).

Suppose failures occur with $k\to0$. Use compact omega sets disjoint
from equilibrium as before and take convergent parameter subsequences.
Dilution stays bounded by the [fast-dilution test](04_execution_trace.md).
If $m\to0$, the limiting closed system at $k=0$ has only the boundary
point as a complete bounded nonnegative trajectory in its fixed-total class.
Indeed $h'=-(N+O)h$ forces $h=0$, then $y'=Jc$ forces $c=0$ on the
backward limit set. On that set $pr=0$. If r is positive at some time,
it is locally positive, forcing $p=t=z=a=0$ on an interval, impossible.
Thus $r=0$ there. The remaining enzyme in $a,z,t$ is governed by the
stable transient system of the large-enzyme proof, so only $p=E$
remains. Since $y=R$ on this backward limit set, monotonicity forces
it everywhere and the same argument applies.

By compactness the failing sets collapse to this point. The restricted
linearization there is Hurwitz: first h decays, then the r,c subsystem
has matrix
\[
 \begin{pmatrix}-bE&I\\ bE&-I-J\end{pmatrix}
\]
of negative trace and positive determinant, then the stable a,z,t
subsystem is driven by h and c. In a sufficiently small neighborhood
the difference of any two complete trajectories solves this limiting
stable linear system with forcing of norm at most $o(1)$ times their
difference norm, by smoothness. Integrating from the past forces the
difference to vanish, a contradiction.

## Dilution bounded away from zero

Take $m\to m_0>0$. In what follows coefficients are those of the actual
systems. Use invariant averages [ ] as in the large-enzyme proof,
dividing by the sum of the mean squares of all eight absolute deviations
$\delta x=x-x_*$ from positive equilibrium. Again $\simeq$ indicates
errors tending to zero in this norm, or absolute value for numbers.
Throughout, r and $r_*$ are uniformly positive by their supply and
bounded rate of loss. The h equation gives $h=O(k)$ uniformly and
$\|\delta h\|=O(k)$ by comparison and the bounded product coefficients.

### Lower bound from the regulator

Put $u=y+h$, $R=I_R$. The exact identities are
\[
 u'=Jc-Oh-mu,\qquad r=R-u-c,\qquad
 bp=-(\log r)'+(Ic+Oh+mR)/r .
\]
Let $v$ be the bounded output of $v'=Jc-mv$. Then $u-v=O(k)$
uniformly, and $\|\delta u-\delta v\|=O(k)$ with $v_*=Jc_*/m$.
In particular $r_1=R-v-c$ is uniformly positive. Put $w=mv/J$.
At the maximum of v on the invariant set $c=w$, so
$R-v-w$ is uniformly positive throughout. Also $R-v-c_*$ is uniformly
positive: $R-v\ge mR/(m+J)$ using the maximum bound, whereas
$(1+J/m)c_*=R-r_*+Oh_*/m$.

Multiplying the subtracted p identity by $\delta c$ and averaging gives
\[
 b[\delta c\,\delta p]\simeq
 -[v'\log(r_1/r_{1*})]+
 \left[(c-c_*)\left(\frac{Ic+mR}{R-v-c}
                       -\frac{Ic_*+mR}{R-v_*-c_*}\right)\right].
\]
Indeed $-[\delta c(\log r)']=-[u'\log(r/r_*)]$ by integration by parts.
Replacing u by v in the centered smooth functions costs a vanishing
norm error by uniform closeness and the bound on their deviation
difference. All products in the estimate have bounded rescaled norms
for each factor. The first term on the right is nonnegative: subtract
$\log((R-v-w)/r_{1*})$ inside the product and use $v'=J(c-w)$.

For fixed v the second integrand is convex in c between w and c.
Polynomial division leaves an affine term plus a positive multiple of
$1/(R-v-c)$ since $R-v>c_*$. The linear term in the tangent estimate
at w integrates to zero, being a function of v times $v'$. At w the
integrand is nonnegative since $(Iw+mR)/(R-(1+J/m)w)$ increases with w
and $v_*=Jc_*/m$. Thus $[\delta c\,\delta p]\ge-o(1)$.

### Upper bound from the enzyme

Write $X=\delta(a+h+z+t)$. Then $\delta p=-\delta c-X$ and
$X'=J\delta c-F\delta t-mX$. The stable linear enzyme subsystem gives
$F\delta t\simeq J L(s)\delta c$ with $s$ differentiation and
\[
 L(s)=\frac{FC}{s+m+D+F}\,
 \frac{1}{s+m+B+C-AB/(s+m+A)-DC/(s+m+D+F)}.
\]
This follows by eliminating a and t from their linear equations with
z and neglecting vanishing $\delta h$ forcing in the stable system on
$(a+h,z,t)$. The last factor is a diagonal resolvent of the transient
matrix. Diagonal similarity symmetrizes it by scaling the two edges
with rates A,B and C,D to $\sqrt{AB}$ and $\sqrt{CD}$. Hence L is
a positive mixture of cascades of two decaying exponential filters.
Its gain at zero is at most one since at zero dilution it is one and
dilution shifts the argument by m.

Let $\xi$ be the bounded solution of $\xi'+m\xi=\delta c$. Then
$X\simeq J(\xi-L\xi)$. As in the large-enzyme proof
$[\xi' L\xi]\le0$ and $\|L\xi\|\le\|\xi\|$. Thus
\[
 [\delta c X]\simeq J\big(m[\xi(\xi-L\xi)]-[\xi'L\xi]\big)\ge-o(1).
\]
The two bounds force $\|\delta c\|\to0$. All other deviations vanish
in norm by the stable equations on the enzyme and u, the h estimate
and the totals. This contradicts normalization.

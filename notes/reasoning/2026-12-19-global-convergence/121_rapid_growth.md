# Rapid catalytic transfer at arbitrary growth

**Theorem.** The [rapid transfer theorem](119_rapid_closed.md)
holds for **all** dilution rates. Thus, by [117](117_transfer_faster.md),
for compact positive ranges of $B/A,C/D,F,O$ and any positive
lower bound on J, sufficiently large $\min(A,D)$ gives global
convergence whenever $I+J\ge O$, uniformly in all remaining
parameters. Use [04](04_execution_trace.md) for rate names
and the stationary boundary exception in the closed model.

In particular there is no upper comparison on successful transfer,
even relative to the speed at which EnvZ exchanges nucleotide.
The proof uses the free concentrations on a putative basin boundary.
When both association and transfer become fast, the possible area
growth reduces to a single planar determinant.

## Pool and flux bounds

Argue along failures with $A,D,J\to\infty$, setting $O=E=1$.
Use the invariant support of [36](36_transverse.md), including
the equilibrium separately for concentration bounds. Keep
$Z,u,Q,M,X,U,H,P,x,T,K=N+1$ as in 119. Thus X and U are
deviations of Z and u divided by M, and $G=X-U$.
The three-row comparison of [98](98_fast_output_exchange.md)
still bounds $H,x,T$ uniformly, before any upper bound on m.
Indeed replace K in the comparison by $K+m$ and use
$\gamma=ky_* /(K+m)=h_*/a_*$. This is bounded since
\[
 (1+m)h_*\le Ft_*,\quad (A+m)a_*+mh_*=Bz_*,\quad
 t_*=Cz_* /(D+F+m).
\]
Absorb $mh_*\le Ft_*=O(z_*)$ into $Bz_*$, and use bounded
$(A+m)/(B(1+m))$. The other two rows gain diagonal loss m.
As in 98 this also justifies $M>0$.

Write $D_1=X+P$. With $g=br,v=bp_*$ we have
\[
\begin{aligned}
 X'&=J(D_1-X)+FT-mX,\\
 D_1'&=I(X-D_1)-gD_1+v(G-D_1)+FT-mD_1,\\
 G'&=FT+H-mG .                                               \tag{1}
\end{aligned}
\]
If m diverges, first $G=o(1)$, then at the joint absolute
maximum of the first two rows their modulus is at most
$\|G\|+\|FT\|/m$. This contradicts normalization, so m is bounded.

At maximal Z we get $m(1-Q)\le FQ$, hence $m=O(Q)$.
The actual difference satisfies
$(u-Z)'=Ft-h-m(1+u-Z)$, giving $mu=O(Q)$ at once by taking
the maximum of the difference. Now put $j=Jc,L=bpr-Ic$. Then
\[
 j'=J(L-j)-mj,\qquad
 L'=br(Ft-L)+bp(h+m(u+c)-L)+I(j-L)-mL .
\]
This follows by $p'=Ft-L-mp,\ r'=h-L+m(u+c)$.
At a negative minimum of L its derivative would be positive.
At maximum j use $j\le\max L$, then at maximum L obtain
$\max L\le C_0 Q+(m/J)\max j$. Consequently
\[
 j,L,|Z'|,|u'|,|p'|,|r'|=O(Q),\qquad
 B_0 pr=(JL+Ij)/(I+J)=O(Q),\quad B_0=bJ/(I+J).             \tag{2}
\]
The shifted bound of [06](06_logarithm.md) gives
$y\le C_1(Q+K/k)$.

## Uniform continuity on the deviation scale

We need that X,U have oscillation $o(1)$ on intervals of lengths
tending to zero. In (1) G is uniformly Lipschitz. If
$B_0(p_*+r_*+M)$ is bounded then $JP$ is bounded by the
scalar P equation in 116 with forcing $-gX-vU$ and damping
$I+J+m+g+v$, since $|P|\le1$. This suffices.

Otherwise pass to divergence of this quantity. At each time
let $\hat p,\hat r>0$ have product $p_*r_*$ and difference
$p-r=p_*-r_*-MG$. They are 1-Lipschitz functions of the
difference, so their derivatives are $O(M)$. Put
$e=p-\hat p=r-\hat r,\ d=c-c_*$ and $\lambda=b(r+\hat p)$.
Then
\[
 e'=-(\lambda+m)e+Id+O(M),\qquad d'=\lambda e-(I+J+m)d .
\]
Indeed $b(pr-p_*r_*)=\lambda e$ and $\Delta p=O(M)$.
At a maximum of $|e|+(1-J/(2(I+J)))|d|$ we have
\[
              B_0(r+\hat p)|e|+J|d|\le C_2 M
\]
by the upper derivative inequality (also at zeros). If there
$|e|\ge\epsilon M$, then $r+\hat p\ge|e|$ by positivity,
and $r+\hat p\ge p_*+r_*-O(M)$ by the Lipschitz bound.
This contradicts divergence. Hence $|e|+|d|=o(M)$ uniformly,
and $X=(p_*-\hat p)/M+o(1)$ gives the desired continuity.
This argument applies along every subsequence.

## Very strong removal binding

When $kQ/K\to\infty$, (2) supplies the absolute pool derivative
bounds needed for the large-binding arguments of
[99](99_exchange_area.md) if K diverges and
[116](116_overlap.md) if K stays bounded. In both cases
$u-h=o(Q)$. Thus $H=U+o(1)$ unless $M=o(Q)$ after extraction.
In that case $Z/Q\to1$ and $h=h_*+o(Q)$ uniformly, so the
nucleotide rows track the equilibrium to $o(Q)$ and $ka/K$
diverges uniformly as in 99, using $h_*\le Ft_*$.
Freeze U on a preceding interval of length
$(\inf ka)^{-1/2}$. In
$H'=ka(U-H)+ky_*(x-H)-(K+m)H$ the last two terms are
$O(K+m)$, and the frozen input error is $o(1)$ by the preceding
section. Thus again $H=U+o(1)$.

The same continuity allows the stable nucleotide comparison
on windows of length $\min(A,D)^{-1/2}$, giving
$FT=-fG+o(1)$ with $f=F\pi_t$ as in 98. Now use the end of 99:
$G'=X-(1+f+m)G+o(1)$ gives the required maximum bound, and
the last-reset contradiction applies with the absorption of
$o(1)B_h$ detailed in 119 for unbounded J.

## Area records and two fast rows

Take $kQ/K$ bounded henceforth. Use (1) now for **tangent**
rows, so $v=bp$ and $g=br$. Write $Y=(X,D_1)$.
The remaining tangent rows satisfy
\[
\begin{aligned}
 H'&=ky(x-H)+ka(X-G-H)-(K+m)H,\\
 x'&=AH-(A+B+m)x+BT+BX,\\
 T'&=Cx-(C+D+F+m)T-CX .                                   \tag{3}
\end{aligned}
\]
Here $ky/K,ka/K$ are bounded by (2) and the shifted bound.
If K is bounded, take $R_f=(x,T)$ as fast rows and $G,H$
as slow. Otherwise take $R_f=(H,x,T)$ fast and G slow.
The homogeneous fast block satisfies the strict weighted
comparison of 98 with row speeds $A+B,C+D+F$ and, when
included, $K+m$. Denote the speeds by $s_i$. Thus in a fixed
weighted maximum norm the row margins are at least $c_3 s_i$
and all other inputs to each such row have coefficients $O(s_i)$.

Use the [area record construction](116_overlap.md) in these six
coordinates, with a vanishing positive scalar weight on areas.
On expanding past intervals all pair determinants have modulus
at most one, with one attaining one at zero. All subsequent
vanishing estimates are uniform on fixed compact past intervals,
allowing a longer interval for initial transients. The weight
contributes only bounded vanishing errors.

First take $B_0$ bounded and $B_0r$ bounded at the record.
Then $B_0r,B_0p$ have uniformly bounded derivatives by (2),
and are bounded on each compact past interval. Put
$P=D_1-X,\ \lambda=J/(I+J),\ X_0=X+\lambda P,\ U_0=X_0-G$.
The change and its inverse are uniformly bounded. We have
\[
 X_0'=FT-mX_0-B_0rD_1-B_0p(D_1-G),\qquad
 P'=-(I+J+m)P-gD_1-v(D_1-G).
\]
Thus $X_0$ is another slow row, and in P the last two terms
have coefficients $O((I+J)/J)$. Wedging P against slow rows
gives vanishing pairs by scalar damping. Wedging against fast
rows gives the same by the weighted row comparison with
additional damping $I+J$, since fast inputs from slow rows
now involve vanishing pairs and $P\wedge P=0$.

If K stays bounded the nucleotide rows in determinants can
therefore be replaced by
$x=H+\pi_a(X_0-H), T=-\pi_t(X_0-H)$ up to vanishing errors.
Indeed subtract these formulas, wedge against slow rows and
use the strict fast comparison, then take the residual pair
with trace damping. The remaining three rows $(-X_0,U_0,H)$
give exactly the area calculation of [61](61_area.md) up to
vanishing errors with $i=B_0r,j=B_0p,u=\pi_a ky,v=ka$ there.
The coefficients are bounded on the **whole** limiting past
if $B_0r$ is bounded there. In fact even without this last bound
the contraction is uniform: the i and j maps in 61 send every
vector into the first two coordinates with third coordinate
zero. To ensure a killing word independently of these clocks,
suppress the bounded u,v,N clocks and require one O followed
by one f in a unit interval with no other O or f. After O the
vector lies on the third axis. Any intervening i or j kills
it, and otherwise f kills it. The event probability is uniformly
positive. Thus the limiting bounded past area vanishes, a
contradiction. Equivalently apply this uniform estimate on
each fixed terminal interval and then increase its length.

If K diverges, (2) gives the hypotheses for the freezing argument
of 99, equations (1) and (2) there. In detail the actual pools
vary by $O(Q\ell)$ over windows $\ell=\min(A,D,K)^{-1/2}$,
so $ky/(K+m),ka/(K+m)$ vary by $o(1)$ there by frozen tracking.
In determinants substitute
\[
 H=lX_0+j_0 U_0,\quad
 (l,j_0)=\frac{(\pi_a ky,ka)}{K+m+\pi_a ky+ka}
\]
and the same nucleotide formulas as above. To see this,
freeze the coefficients at the endpoint and subtract the
three formulas. The fast equations have forcing $o(s_i)$
and $O(s_i)$ times P. Wedge against slow rows first and
then against residuals, using the already vanishing P pairs.
The residual pair comparison has weights the products of row
weights and margins $c_3(s_i+s_j)$ by adding the two row
bounds. This justifies the substitution. The remaining
$X_0,U_0$ determinant has scalar coefficient
$-f(1-l)-j_0-B_0(r+p)-2m$ up to vanishing errors.
It is uniformly negative since $1-l$ stays bounded below,
again impossible.

## Forgetting in the other two cases

Suppose $B_0\to\infty$, or $B_0$ is bounded and $B_0r$
diverges at the record. In the latter case it diverges
uniformly on compact past intervals by (2). We claim that
the homogeneous Y block of (1) has propagator tending to
zero on every fixed positive length interval in a compact
past window, uniformly over translations there. Drop m,
which only helps. Its maximum row sum is obtained by starting
both entries at one:
\[
 \xi'=J(\eta-\xi),\qquad
 \eta'=I(\xi-\eta)-b(p+r)\eta .
\]
Then $0\le\eta\le\xi\le1$ and $\xi$ is nonincreasing.
If $\xi$ stays above some $\epsilon>0$ on a translated
interval of fixed length, then
\[
 \int(\xi-\eta)\le1/J,\qquad
 \int B_0(p+r)\eta\le1
\]
by integrating the first equation and the weighted sum
$(1-\lambda)\xi+\lambda\eta$. This excludes the second
case immediately.

In the first case $p\to0$ uniformly on that interval by
the derivative bound (2) and $\eta\ge\epsilon$ outside
a set of vanishing measure with $\epsilon$ halved. Hence
$\int B_0pr\eta\to0$ and, by (2), $\int B_0pr\to0$.
Since $B_0pr=j+(j'+mj)/(I+J)$, we obtain $\int j\to0$.
But $c=j/J=o(1)$ and $Z=1-p-c\to1$. The Z and u balances
give $\int Ft\to0$ and $\int h\to0$ for the latter provided
the change in u vanishes. To justify this last point,
$\int B_0r\eta\le1$ likewise forces $r\to0$ uniformly by
(2), so $u=R-r-c$ has vanishing change. Integrating the
t and $a+h$ balances then gives $\int z,\int a\to0$
by bounded endpoint terms and the exchange ratios.
This contradicts $Z\to1$ and proves the claim.

## The planar determinant

On the past record interval solve
\[
 \theta'=J(\zeta-\theta),\qquad
 \zeta'=I(\theta-\zeta)-g\zeta+v(1-\zeta)
\]
from zero at its left end. Both coefficients stay in $[0,1]$.
Replace Y by $\widetilde Y=Y-(\theta,\zeta)^\top G$.
The equations for these residuals have precisely the homogeneous
Y block plus terms with uniformly bounded coefficients, since
$G'$ has bounded coefficients. The coordinate change and its
inverse are bounded. Wedging against each slow row gives
vanishing pairs by forgetting and bounded forcing. Indeed the
homogeneous propagator is nonexpansive, and on any short fixed
preceding interval its initial contribution tends to zero
while the forcing costs at most a constant times the length.
The residual pair itself vanishes by trace damping at least J.

For mixed pairs of $\widetilde Y$ with $R_f$, the homogeneous
blocks act separately on the two indices. The first has
nonpositive row sums and the second has the strict weighted
margins above. The forcing in row i is bounded plus $o(s_i)$
since all pairs of $\widetilde Y$ against slow rows and itself
vanish. Weighted comparison again gives vanishing. Therefore
in all determinants $X=\theta G,\ D_1=\zeta G$ up to $o(1)$.
If K diverges there is only one slow row. Wedge (3) against
G and then against fast rows. The strict fast comparison and
its product version give vanishing of every remaining pair.
There is no need to differentiate $\theta$ in these comparisons.

Finally let K stay bounded and write $Y_0=G\wedge H$.
For the nucleotide rows, subtract the responses to H and G
separately. The H response is
$(1-\pi_a,\pi_t)^\top H$ in $(x,T)$, and the G response is
$(d_x,d_T)^\top G$ where
\[
 d_x'=-(A+B)d_x+Bd_T+B\theta,\qquad
 d_T'=Cd_x-(C+D+F)d_T-C\theta
\]
from zero at the left end. These coefficients stay bounded
by the weighted row comparison. Substitution into (3) leaves
only terms with bounded coefficients and the fast input
$(B,-C)^\top\widetilde Y_1$. Thus the two formulas hold
in determinants up to vanishing errors by the same successive
comparisons against slow rows and then each other. In particular
$T\wedge H=d_T Y_0+o(1)$ and $G\wedge x=(1-\pi_a)Y_0+o(1)$.
No pointwise sign on $d_T$ is needed. The response equations
give
\[
 Fd_T=-f\theta+\left[
 f\left(\frac{d_x}{A}+\frac{1+B/A}{C}d_T\right)\right]' .
\]
Consequently the scalar determinant satisfies
\[
 Y_0'=(Fd_T-K-\pi_a ky-ka-2m)Y_0+o(1).
\]
The derivative correction has a uniformly vanishing primitive,
so propagation over length L is bounded by $\exp(-L+o(1))$.
Letting L tend to infinity forces $Y_0$ to vanish. Every
original determinant then vanishes at zero, contradicting
the record. This proves the theorem.

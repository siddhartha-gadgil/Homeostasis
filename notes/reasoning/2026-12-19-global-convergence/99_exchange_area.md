# Fast exchange at every dilution rate via a planar adjugate

**Theorem.** In [98](98_fast_output_exchange.md) impose
\[
                 O\le f_\infty=\frac{F(C/D)}{1+B/A+C/D}.
\]
Then its conclusion extends to **every dilution rate**. More precisely,
for compact positive ranges of $B/A,C/D,F,J,O$ there is a common finite
threshold on $\min(A,D,N)$ above which every nonnegative start at
$m>0$ tends to the positive equilibrium, for arbitrary $b,k,I,E,R>0$.
The closed classification holds as in 98 even without the inequality.

Here the comparison uses the release of unphosphorylated OmpR from the
output complex and the phosphorylation rate of EnvZ averaged over its
three exchanging nucleotide states. The transfer complex may have
arbitrary residence due to dissociation within the stated ranges for J.
We use the topology of an attraction basin to force a nondecaying
area, then rule it out by a planar flow calculation.

## An area lemma

Let $f,O,J>0$, $I,m\ge0$ be constants. Let $l,j,g,v$ be bounded
continuous nonnegative functions on the past half-line with
\[
           l+j\le1,\qquad Ol\le f(1-l).
\]
For the three tangent rows $(X,U,C_1)$ consider
\[
 \binom{X}{U}'=(M-m\,{\rm Id})\binom{X}{U}+J{\bf1} C_1,\qquad
 M=\begin{pmatrix}-f(1-l)&fj\\-Ol&-Oj\end{pmatrix},
 \quad C_1'=-gX-vU-(I+J+m+g+v)C_1 .
\]
If $d=f(1-l)+Oj$ is bounded below by a positive constant, **every
bounded past solution of the exterior square vanishes**. For the
argument with translated maxima below assume the coefficients uniformly
continuous, or take weak star limits of bounded translates (the same
linear inequalities and integral equations hold).

Let $\Phi(t,s)$ propagate M alone. Moving s backwards from t,
$q=\operatorname{adj}(\Phi(t,s)){\bf1}$ and $D_0=\det\Phi(t,s)$ obey
\[
 \dot q_1=-j(Oq_1+fq_2),\qquad
 \dot q_2=Ol q_1-f(1-l)q_2,\qquad \dot D_0=-dD_0.
\]
The hexagon $|q_i|,|q_1-q_2|\le1$ is invariant. At $q_1=1$,
$q_2\ge0$; at $q_2=1$ use the rate inequality. At $q_1-q_2=1$
use $-O(l+j)q_1+f(1-l-j)q_2\le0$. Negation gives the other faces.
This also bounds every entry of $\Phi$ uniformly, by starting the
adjugate equation on each coordinate vector. Moreover
\[
                          D_0-1<q_i\le1 .
\]
Indeed $q_2\le q_1+1$ gives
$(q_1+1-D_0)'\ge-j(O+f)(q_1+1-D_0)+jO+f(1-l-j)D_0$,
and $q_1\ge-1$ gives
$(q_2+1-D_0)'\ge-f(1-l)(q_2+1-D_0)+f(1-l)-Ol+OjD_0$.
Both start at one.

Write $Y=X\wedge U$ and $L=(X\wedge C_1,U\wedge C_1)^\top$.
Between resets, suppress g,v. Apart from common damping $2m$,
\[
 L'=(M-(I+J){\rm Id})L,\qquad Y'=-dY+J(L_1-L_2).
\]
At rates g,v replace L by $(0,Y)$ or $(-Y,0)$ respectively,
leaving Y unchanged. Taking expectations gives exactly the area
equation. After either reset, the multiplier from Y immediately
before the reset to Y after elapsed time h with no further events
is, with common damping omitted,
\[
 D(t,s)-\int_s^t J e^{-(I+J)(r-s)}D(t,r)q_i(r,s)\,dr,
 \qquad D(t,r)=\det\Phi(t,r),\quad h=t-s.
\]
Here $q_1=\Phi_{22}-\Phi_{12}$ and $q_2=\Phi_{11}-\Phi_{21}$.
This is a weighted average of $D(t,s)$ and
$D(t,r)(D(r,s)-q_i(r,s))$ with integral weight at most one.
Its modulus is strictly below one for every $h>0$. For arbitrary
initial data the no-event propagator decays uniformly to zero
by the bound on $\Phi$, exponential decay of D and $I+J>0$.

Translate a sequence approaching $\sup|Y|$ to zero, passing to a
bounded past solution attaining the supremum by compactness.
Condition on the last event before zero starting at time $-T$.
The pre-event conditional expectation is the deterministic solution
there since the clocks are prescribed. As $T\to\infty$ the no-event
contribution vanishes. The remaining distribution has mass at most
one on finite positive ages (densities given by each rate times
survival to zero). The strict multiplier bound contradicts a positive
supremum. For $Y=0$, L vanishes by decay from the past. This proves
the lemma.

## Scaling on a hypothetical basin boundary

Suppose failures along $A,D,N\to\infty$. Normalize $E=1$.
By [65](65_catalytic.md) and [64](64_turnover.md) we may take
$m,I,b$ bounded. Use the compact interior support supplied by
[36](36_transverse.md), adjoining the equilibrium to the set for
bounds. Put
\[
 Z=a+h+z+t,\quad u=y+h,\quad Q=\max Z,\quad K=N+O+m,\quad
 \kappa=k\pi_a/K
\]
with $\pi$ and f as in 98. We use the same symbols for subsequential
limits, in particular $f\to\lim f_\infty$. Uniformly,
\[
 c,m,mu,|Z'|,|u'|=O(Q),\qquad y\le Z-h+o(Q)+S,
 \quad S=A CF(N+O)/(B(D+F)kO).
\]
Indeed integrate $Z'=Jc-Ft+m(1-Z)$ over a future unit interval
using $c'\ge-(I+J+m)c$ and $t\le Q$. This bounds c and
$m(1-Q)$, hence m. At maximal u use $u'=Jc-Oh-mu$.
The last inequality is [06](06_logarithm.md), with
$\kappa S=f(N+O)/(OK)$.

First suppose $\kappa Q$ bounded. Both $ky/K,ka/K$ are bounded.
The fast rows $h,a+h,-t$ track their instantaneous stationary
values to $o(Q)$, in particular
\[
 a=\pi_a(Z-h)+o(Q),\quad t=\pi_t(Z-h)+o(Q),\quad
 h=\kappa(Z-h)(u-h)+o(Q).                                     \tag{1}
\]
Here are details. Freeze Z,u at the right endpoint of a window
of length $\ell=\min(A,D,K)^{-1/2}$, solve the displayed scalar
binding equation exactly on $[0,\min(Z,u)]$ (the difference of
the two sides increases with slope at least one), and use the
corresponding nucleotide fractions. Subtract these frozen rows.
The difference equations are (1) of 98 with $\gamma$ replaced
by k times frozen free output divided by K, $w=ka$, and extra
loss m on the last two actual rows. Input errors divided by the
respective row speeds $K,A+B,C+D+F$ are $O(\ell Q)$.
The strict weighted row estimate there, valid for any bounded
nonnegative $\gamma$, gives (1) by comparison and decay.
The frozen root is Lipschitz in Z,u with both partial derivatives
between zero and one. Hence $ky/K,ka/K$ oscillate by $o(1)$ on
these windows and have locally uniformly convergent subsequences
on translated intervals.

## Passing the area record to the lemma

Use the [record construction of 96](96_uniform_phosphorylation.md)
in rows
\[
 (X,U,C_1)=(\delta Z,\delta u,\delta c),\qquad
 (H,x,T)=(\delta h,\delta(a+h),-\delta t).
\]
All fifteen weighted determinants are bounded by one on expanding
past intervals, one attaining modulus one at zero, with added
scalar growth $\epsilon_n\to0$. The slow equations are
\[
 X'=JC_1+FT-mX,\quad U'=JC_1-OH-mU,\quad
 C_1'=-gX-vU-(I+J+m+g+v)C_1,\quad g=br,\ v=bp .
\]
The fast equations are exactly those in the tracking argument
with $\gamma=ky/K$ and the two extra losses on variations.
In every determinant the fast rows may be replaced up to $o(1)$ by
\[
 H=lX+jU,\quad x=H+\pi_a(X-H),\quad T=-\pi_t(X-H),\qquad
 (l,j)=\frac{(\pi_a ky/K,ka/K)}{1+\pi_a ky/K+ka/K}.           \tag{2}
\]

For precision, subtract the linear expressions (2) with coefficients
frozen at the right endpoint of each preceding window of length
$\ell$. Their fast residual equations have the cooperative homogeneous
block of 98 and forcing with coefficients $o(1)$ times the row
speeds, since the subtracted expressions involve only X,U with
bounded derivative coefficients. Wedge first against X,U.
The strict row comparison gives $o(1)$ on the second half of the
window since all transformed determinants are bounded. For pairs
of residuals use the same estimate with weights the products of
the row weights. The absolute off-diagonal row sums after weighting
are bounded by the sum of those of the two original rows, and the
diagonal is the sum. Finally wedge residuals against $C_1$ on the
second half. The extra damping $I+J+m+g+v$ absorbs the added
$g,v$ times already small mixed determinants. This proves (2)
at the endpoint uniformly on compact past intervals.

Consequently $Y,L$ of the lemma satisfy its area equations up to
uniformly vanishing additive errors, since g,v occur only in the
exact slow transfer row. At least one slow determinant survives at
zero. In the limit $Ol\le f(1-l)$ follows from
$\pi_a ky/K\le ka/K+f/O+o(1)$ by (1), the shifted bound and
$O\le f$ in the limit. Also $1-l$ stays bounded below.
The derivatives of g,v are bounded by a constant times $1+g$
by the free balances and bounded b. Thus either g stays bounded
on compact past intervals or tends uniformly to infinity there.
In the divergent case the L equation gives $L=(0,Y)+o(1)$
by scalar damping and bounded $Y'$. The limit then obeys
$Y'=-(d+J+2m)Y$, impossible for a nonzero bounded past solution.
In the locally bounded case pass to a limit by equicontinuity.
The lemma applies with one minor extension. If g is unbounded on
the whole past, translate again to approach $\sup|Y|$. The same
derivative bound for g gives the same alternatives, and divergence
again forces zero. Otherwise the supremum is attained in a limit
with locally bounded rates, sufficient for the last-event argument
on each finite interval and its limit. The other coefficients are
uniformly bounded and equicontinuous in the limit by the tracking
estimates and the free balance for p when g is locally bounded.
If Y vanishes throughout, the additional damping g only strengthens
decay of L. This excludes the area record.

## Large binding on the scale of the active sensor pool

Suppose instead $\kappa Q\to\infty$. Then $y=o(Q)$ uniformly.
Indeed repeat the frozen comparison proving (1) with a smaller
association constant $\tilde k=L K/Q$ for any fixed $L>0$.
The true h equation has an extra nonnegative input
$(k-\tilde k)ay$. Thus the same cooperative comparison gives
the lower bound $h\ge h_L-o(Q)$, where
$h_L=L\pi_a(Z-h_L)(u-h_L)/Q$. Since $u\le Z+o(Q)$ by the
shifted bound, $u-h_L\le Q/\sqrt{L\pi_a}+o(Q)$. Now let L grow.

Use the deviations and normalization of 98 on the support and the
equilibrium, writing M for the maximum deviation there as in 98.
We claim $H=U+o(1)$ in normalized rows. This follows immediately
unless $M/Q\to0$ along a subsequence. In that case $Z/Q\to1$
uniformly and $u=u_*+o(Q)$. The nucleotide rows track the constant
fractions of $Z_*-h_*$ to $o(Q)$ by their stable two-row comparison.
In fact $Z_*-h_*$ is bounded below by a positive multiple of Q.
Otherwise $Ft_*=o(Q)$, hence $Jc_*\le Ft_*=o(Q)$ and
$Oh_*\le Jc_*$, contradicting $Z_*/Q\to1$. Thus $ka/K\to\infty$
uniformly. The normalized fast rows are bounded as in 98 since
$ky_*/K$ is bounded. Indeed $Oh_*\le Ft_*$,
$h_*=ka_*y_*/K$, and
$(A+m)a_*+mh_*=Bz_*$ with $t_*=Cz_* /(D+F+m)$,
so $t_*/a_*$ is bounded by absorption for large B.
The H equation at a maximum of $|H-U|$ now gives the claim
since $U'$ is bounded and $ka/K\to\infty$.

The slow variation of normalized X,U and the two nucleotide
equations therefore give $-FT=f(X-U)+o(1)$ uniformly by the
same frozen comparison. Consequently
\[
 G'=OX-(f+O+m)G+o(1),\qquad G=X-U,
\]
giving precisely the bound (2) of 98 at an absolute maximum.
Use $W=X-\rho G$, $\rho=f/(f+O)$, $s=f(1-\rho)$.
Then $W'=JP-(s+m)W-s\rho G+o(1)$ and P, the normalized
transfer complex deviation, has extra damping m. The last-reset
proof of 98 applies unchanged with $\psi=0$ and both propagation
coefficients multiplied by $e^{-mh}$ at age h. The continuing
input is bounded as before since its kernel only decreases,
and the additive error costs $o(1)(1-E_h)$ since s is bounded
below. This contradiction proves the theorem.

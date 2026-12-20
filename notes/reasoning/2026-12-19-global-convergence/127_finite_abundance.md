# Regulator excess with finite nucleotide exchange

**Theorem.** In [physical notation](04_execution_trace.md), let the
seven positive rates $A,B,C,D,F,N,O$ range over a compact subset
of the union of these two regions:

* $O\ge\max(A,F)$ and at least one of $A\le F,C\le F,2D\ge F$.
* $N\ge F+O$ and at least one of $A\le6F,C\le F,2D\ge F$.

For sufficiently large total OmpR to EnvZ ratio $R/E$, there is
global convergence for every $m\ge0$ and arbitrary positive $b,k,I,J$,
with the closed boundary convention of 04. The threshold is uniform
in those five parameters.

For example ADP release no faster than autophosphorylation and
autophosphorylation no faster than catalytic phosphate removal
suffice at high regulator abundance. The second test allows slow
removal when bound OmpR-P often escapes with its phosphate.
This permits delays in nucleotide exchange and in both complexes
simultaneously. The abundance direction agrees with
[Cai and Inouye](https://pubmed.ncbi.nlm.nih.gov/11973328/).
The proof gives neither an abundance cutoff for their strain nor
an estimate of its reaction rates.

## Limit at high regulator abundance

Normalize $E=1$ by scaling both association constants. Suppose
failures along $R\to\infty$. As in [107](107_regulator_excess.md),
use compact interior invariant sets disjoint from equilibrium,
adjoin the equilibrium for estimates and pass to subsequences.
By [71](71_small_pools.md) k stays bounded below, by
[40](40_diameter.md) m is bounded, and by
[06](06_logarithm.md) y and hence $R-r$ are bounded.
Put $s=m+\partial_t$, $P_1=p+c$, $j=Jc$ and
\[
 \ell=(bR+I+J)/(bRJ),\qquad \tau=1/(bR+I+J).
\]
By [78](78_uniform_transfer.md), J stays bounded below and
$\ell$ bounded above. By [80](80_rapid_growth.md), $\ell$ stays
bounded below since the closed set point stays bounded. Also
$0<\tau\le\ell/4$. The exact equations include
\[
 sP_1=Ft-j,\quad \ell(1+\tau s)j=P_1+(r/R-1)p,\quad
 s(a+h)=Bz-Aa,\quad s(y+h)=j-Oh,\quad st=Cz-(D+F)t .
\]
Here t as a species denotes ATP-bound sensor.

Use deviations from equilibrium divided by the maximum absolute
species deviation M. This is positive and bounded. The stable j
filter bounds j and its normalized deviation since the product
error and its normalized deviation are $O(1/R)$. Consequently
$z,t,P_1,a+h,y+h,w=a-y$ are uniformly Lipschitz on both scales
by the balances and the sensor total. Extract complete trajectories
through points attaining M. As in 107, the j filter gives local
uniform convergence on both scales even when $\tau\to0$.
Then c and p follow from $c=j/J$ and $p=P_1-c$.

For bounded k the binding row
\[
                h'=kay-(K+m)h,\qquad K=N+O
\]
gives the remaining compactness. If $k\to\infty$, first observe
that equilibrium $h_*$ stays bounded below. Otherwise pass to a
limit with $h_*=a_*y_*=0$. If $a_*=0$ then $z_*=t_*=j_*=P_{1*}=0$
by the balances. If $y_*=0$ then $j_*=P_{1*}=t_*=z_*=a_*=0$.
Both contradict the total.

Project a,y to the positive pair $\hat a,\hat y$ with the same
difference w and product $d=a_*y_*=(K+m)h_*/k$. Both functions
of w are 1-Lipschitz, the former increasing and the latter
decreasing. For $e=a-\hat a=y-\hat y$ we have
\[
               e'=-k(y+\hat a)e+O(M)
\]
since $w'=O(M)$ and the a balance differs from $-k(ay-d)$
by $O(M)$. The damping factor $y+\hat a$ dominates $|e|$
and is at least $2\sqrt d-|e|$. Thus at extrema
$|e|=O(M/\sqrt k)$. This proves compactness on both scales
including r by the total. Writing subscript 1 for limiting
normalized deviations, we have
\[
          a_1=\phi(w_1),\qquad y_1=\phi(w_1)-w_1
\]
for a nondecreasing 1-Lipschitz function vanishing at zero,
by extracting the rescaled projection functions on bounded
intervals. The absolute limits satisfy $ay=0$. In all cases
the normalized limit is nonzero at time zero.

## Two signs for the same average

Use limiting coefficients. Write $u+v=\ell$, $uv=\ell\tau$,
$u\ge v\ge0$, and
\[
 W=u+v+suv,\quad P=1+sW,\quad
 Z=((s+B+C)(s+D+F)-CD)P-CF,\quad
 T=Z+A(s+D+F+C)P+ACF W,\quad Q=(s+O)T+ACF .
\]
On either scale $P_1=Wj,\ Ft=Pj$. Realize this filter by
two successive exponential stages following t with mean waiting
times u and v, omitting the second for $v=0$. Each stage also
loses mass at rate m. Their total is $P_1$, and the last sends
flux j to z. This follows by solving the stable stage equations
on the line. Together with z and t this is a transient linear
compartment system driven at z by $Aa+m$. Indeed every state
can reach the exit at z of rate B. The exit flux including
dilution is $Bz+m(z+t+P_1)$. As a filter on input this has
nonnegative kernel and unit integral by mass balance at constant
input. Denote it by $\mathcal L$. Thus
\[
 D_1=-(a+h)'=(z+t+P_1)'=A(a-\mathcal L a)
\]
also for deviations. The constant synthesis term cancels.

For finite limiting k, a stays positive on the compact translation
closure of the absolute limit. At a zero the a balance forces
$z=h=0$, then the z balance forces $m=t=j=0$, then the j filter
forces $P_1=0$, impossible. Put $\eta=1/(K+m)$ and
$Y=ky/(K+m)$. Since $aY=h+\eta h'$, identity (3) of
[126](126_abundant_phase.md) with x replaced by a and f by A
gives for every invariant probability
\[
                      [(a+\eta a')y']\le0.                  \tag{1}
\]
In the graph case the same inequality holds on normalized
deviations. Indeed $a_1 y_1'$ is a total derivative by integrating
$\phi(q)(\phi'(q)-1)$ in q up to $w_1$, and
$a_1'y_1'\le0$ almost everywhere by opposite monotonicity.
The Lipschitz chain rule here follows also by noting that
$w_1'=0$ almost everywhere over the exceptional null set of q.

For nonzero frequencies, or on deviations including constants,
the z,t balances, sensor total and output balance give
\[
 ACF a=Zj,\qquad ACF h=-Tj,\qquad ACF s y=Qj .
\]
Z has no root in $\Re s\ge0$ since $|P|\ge1$ and
$|(s+B+C)(s+D+F)-CD|\ge B(D+F)+CF$ there. Put
$s=m+i\omega,\ x=\omega^2$ and
\[
 V(x)=\Re\{(K+s)Z(s)s(-i\omega)\overline{Q(s)}\}/x.
\]
This is a polynomial with the removable value understood at zero.
The spectral contribution per unit mass of a at nonzero frequency
to (1) is
\[
                 \frac{x V(x)}{(K+m)|s Z(s)|^2}.             \tag{2}
\]
As in 126 use the spectral theorem on the translation closure.
For Lipschitz paths the difference quotients converge in mean
square by almost everywhere differentiability, invariance, Fubini
and the uniform Lipschitz bound. The zero frequency contributes
nothing because of the derivative.

The [exact checker](computations/verify_finite_abundance.py)
verifies $V(x)>0$ for $x\ge0$. Here are the certificate details.
Replace u by $u+v$ and split at $C=F$ by adding the smaller
variable to a nonnegative difference. In the first region use
affinity in A at endpoints $0,F$ for $A\le F$ and $0,O$
otherwise. Replace O by $O+F$ after endpoint substitution.
For the endpoint O with $C>F$ put $D\gets D+F/2$ before the
C substitution. In the second region first subtract
\[
      xABCO\big((1-Fu)^2+(1-Fv)^2\big)/2
\]
and put $N\gets N+F+O$. For $C>F$ either use the D substitution
or test endpoints $A=0,6F$. All ten expansions have nonnegative
coefficients and retain the strictly positive monomial
$B^2 q^4$ in the first region or $B^2 q^3 O$ in the second,
where $q=\min(C,F)$ is the unchanged smaller variable. Thus (1) forces a constant
along almost every path. The stable filters and total then
force j,z,t,$P_1$,h constant, and boundedness and the output
balance force y constant.

## Excluding complete excursions

With finite k, there is a unique limiting equilibrium. Existence
comes by taking limits. At fixed m the stationary j increases
strictly with a, h decreases strictly, and $j=(m+O)h+my$
forces y to increase strictly if $m>0$, contradicting binding
for any two distinct equilibria. For $m=0$ this fixes a and
then binding fixes y.

The limiting linearization is Hurwitz. Work on the fixed sensor
total in coordinates $a,z,t,h,y$ with j also retained if
$\tau>0$. Allow arbitrary positive binding coefficients
$c_1,c_2$ in $H'+(K+m)H=c_1 X+c_2 Y_1$ for deviations of
h,a,y respectively. At zero frequency the same strict slopes
exclude a kernel by the binding row. For a periodic real solution
from an imaginary mode, multiply the derivative of that row by
$\eta(X+\eta X')$ and average. As in 126 this gives
\[
 \eta c_2[(X+\eta X')Y_1']=-[X D_1]-\eta^2[X'D_1']\le0
\]
with $D_1=A(1-\mathcal L)X$. Thus (2) excludes the mode.
Increasing m with the binding coefficients fixed subtracts
a scalar identity multiple and eventually gives stability.
This proves the claim at the original m.

If M tends to zero the normalized limit solves this linearization,
so cannot be nonzero and bounded on the whole line. Otherwise
the absolute limit is away from equilibrium at time zero. An
invariant probability on its backward limit set is concentrated
on the equilibrium by (1) and (2). Local stability excludes such
a path by starting arbitrarily far back near equilibrium.

For diverging k every stationary normalized limit on the closure
is zero. At $m>0$, $y_1$ and $a_1$ have the same strict sign
unless both vanish, contrary to the graph relation. At $m=0$
the stationary equations give $a_1=0$ and the limiting equilibrium
has $a_*>0$ since otherwise $Bz_*=Aa_*=0$ would force
$t_*=j_*=P_{1*}=h_*=0$. Thus $y_*=0$. If M has positive limit
use $ay=0$ to obtain $y_1=0$. If M tends to zero the rescaled
projection for y tends uniformly to zero since the derivative
of $(\sqrt{w^2+4d}-w)/2$ tends uniformly to zero near the
positive limiting $w_*$. In each case the remaining deviations
vanish by the filters and totals.

Consequently both forward and backward limit sets contain zero.
Take intervals expanding to the whole line along which both
endpoint translates tend locally uniformly to zero. Near either
endpoint $w_1'$ tends uniformly to zero on fixed windows by
the difference balance. The graph gives the same in essential
supremum for $a_1',y_1'$. Cut $a_1$ smoothly to zero inside
unit strips at both ends, with uniformly bounded cutoff derivatives,
calling the result g. Reconstruct the output derivative by
\[
           Lg=\frac{\partial_t}{m+\partial_t}\frac QZ g .
\]
For $m=0$ cancel the first ratio, as justified by the output
balance itself. This operator is a derivative plus a constant
multiple of the identity and convolution with an exponentially
decaying causal kernel. It gives $La_1=y_1'$ on the entire line.
The $L^1$ error between Lg and $y_1'$ restricted to the interval
and extended by zero tends to zero. Indeed local errors are
confined to endpoint strips and tend uniformly to zero there.
For the convolution the cut strips cost $o(1)$ by integrability.
The missing past inside and residual tail outside are bounded
at distance r from the corresponding endpoint by $C e^{-cr}$
and tend pointwise to zero by convergence of endpoint translates.

Hence $\int(g+\eta g')Lg\le o(1)$ by the graph primitive and
derivative sign, since both endpoint primitive values tend to
the same limit. But (2) and Plancherel bound this integral below
by a positive constant times $\int |g'|^2$. Indeed
$V/|sZ|^2$ stays positive near zero (possibly diverging) and
tends to one at infinity by the leading terms, including $v=0$.
Thus $a_1$ is constant on every fixed interval. As above this
forces all deviations constant and zero, the final contradiction.

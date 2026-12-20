# Large regulator excess with unrestricted association and transfer

**Theorem.** Use the [physical rates](04_execution_trace.md).
Fix a compact positive range for $N/F$. There are $\epsilon>0$
and $K<\infty$ such that if $A/F,B/F,C/F,D/F,O/F$ differ from
one by at most $\epsilon$, then
\[
                              R/E\ge K
\]
implies global convergence for **all** $b,k,I,J>0$ and $m\ge0$.
Use the closed boundary convention of 04. Here R is total OmpR.
The ratio is in the direction observed in the
[Cai and Inouye measurements](https://pubmed.ncbi.nlm.nih.gov/11973328/).
There is no numerical threshold or calibration of the rates here.

This removes the transfer-speed and output-occupancy conditions in
the high-regulator tests within this family. It complements the
opposite abundance direction of [105](105_all_returns.md).
Unlike the two-stage system of that proof, the limiting circuit
here still contains a complete sensor cycle. We bound the gain
from output complex to transfer flux using the total amount of
sensor, then use the sign method of [104](104_return_motion.md).

## Limit at high regulator abundance

Take time and concentration units giving $F=E=1$, multiplying
the association constants by the original E and dividing rates
by the original F. Suppose failures as $R\to\infty$ and the five
ratios tend to one. Use compact interior omega sets disjoint from
equilibrium as in 04. Take subsequences throughout.
By [71](71_small_pools.md) and [106](106_sensor_binding.md)
k stays bounded above and away from zero. By [40](40_diameter.md)
the limiting m lies in $[0,1]$. Write
\[
  s=\partial_t+m,\quad j=Jc,\quad P_1=p+c,\quad
  l=\frac{bR+I+J}{bRJ},\qquad \tau=\frac1{bR+I+J}.
\]
By [78](78_uniform_transfer.md), l stays bounded. If it tends
to zero then both J and $bRJ/(I+J)$ diverge and the reserve
test of [80](80_rapid_growth.md) applies since the closed set
point is bounded. Thus take limiting $l>0$ and $0\le\tau\le l/4$.
The latter inequality follows from $(bR+I+J)^2\ge4bRJ$.

Denote concentration deviations from equilibrium divided by the
largest absolute deviation M of any species on the set by
$\Delta$. The shifted inequality of [06](06_logarithm.md) bounds
y uniformly, hence also $R-r$, so M is bounded. The exact laws
\[
 s P_1=t_{\rm ATP}-j,\qquad
 l(1+\tau s)j=P_1+(r/R-1)p
\]
use $t_{\rm ATP}$ for ATP-bound sensor. Thus $\Delta j$ is bounded
by the stable first-order filter since the last product has
normalized deviation $O(1/R)$. The normalized derivatives of
$a,z,t_{\rm ATP},h,y,P_1$ are bounded by their balances.
Extract on the whole line through points attaining M. The bounded
Lipschitz input $\Delta P_1$ and uniformly vanishing product error
in the j filter imply convergence of $\Delta j$ locally uniformly,
including when $\tau\to0$ by exponential averaging. Thus the same
holds for $\Delta c,\Delta p,\Delta r$ by $\Delta c=\Delta j/J$
and the totals. The limiting normalized trajectory is nonzero.

The limiting equilibrium has $a_*>0$. Otherwise the h balance
and bounded y give $h_*=0$, then $z_*=t_*=j_*=0$ and the
transfer filter forces $P_{1*}=0$, impossible. On the absolute
limit trajectories a is also bounded below. Otherwise a translate
limit reaches zero and at the minimum its equation forces z and h
zero, then the z equation forces $m=t_{\rm ATP}=j=0$. The
limiting j filter at a zero forces $P_1=0$, again impossible.
This reasoning includes the case $M\to0$.

## Exact transfer identities on the limit

Use H for $\Delta h$, Q for $-\Delta y$, and u for $\Delta j$.
Put $\beta=1/(1+N)$ and $\gamma=\beta k y_*$. Then
\[
 0\le\gamma\le G_m=\frac{(1+m)^2}{2+2m+m^2}.
\]
Indeed $j_*\le t_*=z_* /(2+m)$,
$(1+m)h_*\le j_*$ and $(1+m)a_*=z_*-mh_*$.
Use $\gamma=(1+\beta m)h_*/a_*$.

Write
\[
 \begin{aligned}
 P&=1+ls(1+\tau s),& W&=l(1+\tau s),\\
 B&=(s+1)(s+3),& D&=(s+1)B-(s+2),& A_0&=s^2+5s+5 .
 \end{aligned}
\]
All subsequent transfers use $s=\partial_t+m$ with limiting m.
The normalized transfer equations give $\Delta P_1=Wu$ and
$\Delta t_{\rm ATP}=Pu$. Thus $\Delta z=(s+2)Pu$ and
$\Delta a=BPu-u$ by the z equation. Sensor conservation gives
\[
                 (A_0 P+(s+1)W)u=-H .                         \tag{1}
\]
Alternatively the nucleotide equations with input u and loss sH
give $D\Delta a=(s+2)u-sBH$. By the h and total phosphorylated
output balances,
\[
 \begin{aligned}
 X&=-\beta k a Q,\qquad (1+\beta s)H=\gamma\Delta a+X,\\
 H&=R_0(X+\gamma L u),\qquad
 sQ=Z_0 X+(\gamma Z_0 L-1)u,                                  \tag{2}\\
 R_0&=(1+\beta s+\gamma s B/D)^{-1},\qquad
 Z_0=(1+s)R_0,\qquad L=(s+2)/D .
 \end{aligned}
\]
Here a is the absolute limiting concentration. These identities
can equivalently be read distributionally. Stable proper inverses
on bounded whole-line signals are the convolutions from the past.

## A recycling estimate uniform in the residence times

Use mean absolute value estimates in integrated form. In the
inequalities below write $\|z\|=\int_{-T}^T |z(t)|\,dt$ and
suppress additive bounded errors independent of T. This is
legitimate for a stable proper rational transfer with finite
absolute kernel mass M and finite absolute first moment.
The convolution estimate has coefficient M, and replacing a
translated interval by the original costs at most twice the
first moment times the input supremum. Once integrability on
the line is known the same estimates hold exactly there.

We claim
\[
                            5\|u\|\le\|H\| .                   \tag{3}
\]
For $l\le1$ the polynomial $C=A_0P+(s+1)W$ has a root $-x$
with $1\le x\le(5-\sqrt5)/2<7/5$. Indeed $C(-1)\ge0$ and
at the other endpoint $A_0=0$, $W>0$. For this root the
polynomial $C(s-x)/s$ is Hurwitz. The
[checker](computations/verify_regulator_excess.py) verifies the
cubic Routh inequalities by nonnegative coefficients throughout
$1\le x<7/5,\ 0<l<1,\ 0\le\tau<1/4$, using just the coefficients
of degrees one through four before division. At $\tau=0$ only
the quadratic test is needed. Endpoints in l and $\tau$ follow
by continuity of the roots for fixed degree, or by retaining
the nonnegative real parts of the decay rates after shifting.
Thus $1/C$ has nonnegative impulse response. For a complex pair
in the shifted polynomial, pair its inverse with $1/s$.
The resulting kernel is a positive multiple of the integral
from zero to t of a damped sine, nonnegative by pairing half
periods. The other factors preserve positivity. Undoing the
shift multiplies by $e^{-xt}$. The total mass at zero growth
is $1/(5+l)$, and dilution only decreases it.

For $l\ge1$ put $B_0=P+W/5$. By (1)
\[
 u=-\frac1{A_0 B_0}H+\frac{s}{5A_0}\frac{sW}{B_0}u .
\]
The inverse of $A_0$ has nonnegative kernel of mass $1/5$
before dilution. The kernel of $s/A_0$ has absolute integral
less than $.313$. At zero shift this is twice the maximum of
$(e^{-r_1 t}-e^{-r_2 t})/\sqrt5$ where
$r_{1,2}=(5\mp\sqrt5)/2$. Since $r_2/r_1<8/3$, use
$\max_{0\le x\le1}(x-x^{8/3})=(5/8)(3/8)^{3/5}$.
All kernel estimates continue to hold under $e^{-mt}$ weighting.

The absolute masses of $1/B_0$ and $sW/B_0$ are at most
$1.01/(1+l/5)$ and $5/2$, respectively. At $\tau=0$ this
follows by $sW/B_0=1-(1+W/5)/B_0$. Otherwise write
$B_0=l\tau((s+r)^2+w^2)$ with $r=1/(2\tau)+1/10$,
$r^2+w^2=1/(l\tau)+1/(5\tau)$. Then $w^2\le r^2/3$
by $4\tau\le l$. When the poles are real the inverse has
positive kernel. For $w>0$ the absolute mass of this damped
sine kernel divided by its integral is
$\coth(\pi r/(2w))<1.01$ by summing the half periods
($\pi\sqrt3>5.4$ and $e^{5.4}>201$).

If $\tau\le5$ the normalized numerator of $(1+W/5)/B_0$
is $(s+r)/5+r^2+w^2-r/5$ with nonnegative constant remainder.
Thus for real poles this kernel is nonnegative of mass one.
For a complex pair its absolute integral is at most
$1/(5r)+(r^2+w^2-r/5)/r^2\le4/3$ by bounding the cosine
by one and $|\sin wt|/w$ by t. If $\tau>5$, then $l>20$,
so use $sW/B_0=(s/(s+1/5))(1-1/B_0)$ instead. This proves
both bounds. Absorption now gives (3) since
$1.01/(6(1-.313/2))<1/5$.

## Instantaneous sign versus the delayed terms

As in 104, $R_0$ is a probability mixture of exponential
filters before the shift. Indeed $B/D$ has positive residues
by interlacing. Also $(1+s)L$ has nonnegative impulse response
because its numerator factors with rates one and two pair with
the first two denominator rates less than one and two.
Thus (2),(3) give
\[
 (5-\gamma L(m))\|u\|\le\|X\|.
\]

The measure of $Z_0$ has atom $1/\beta$ at zero. Before
dilution only the smallest pole rate x can contribute positive
mass to the tail, since $B(-1)=0$ and $1-\beta\ge0$.
As in 104 put $d(x)=B(-x)/D(-x)$. Then
$1-\beta x=\gamma x d(x)$ and the positive contribution
has mass at most
\[
                  \frac{1-x}{1+x(1-x)d'(x)/d(x)} .
\]
For $\gamma=0$ the tail has no positive part. Otherwise x
is less than $.2$. For each row the checker gives $x>x_0$
by substitution using $\gamma\le G_m$ and monotonicity of
$G_m$, and bounds this fraction by p up to the first pole
of $B/D$ by clearing its denominator.

| m | $x_0$ | p |
|---|---:|---:|
| 0 through .01 | .148 | .247 |
| .01 through .03 | .147 | .252 |
| .03 through .1 | .145 | .265 |
| .1 through .3 | .140 | .290 |
| .3 through 1 | .130 | .340 |

After dilution the positive part has mass at most $p/(1+5m)$.
The signed tail mass is $Z_0(m)-1/\beta$. Multiply the last
equation of (2) by $\operatorname{sgn}Q$ and integrate.
The atom contributes exactly $-\|X\|/\beta$, while the
integrated derivative is a bounded endpoint term. Thus
\[
 (Z_0(m)-2p/(1+5m))\|X\|
       \le(1+\gamma(1+m)L(m))\|u\|.
\]
But in every row the checker verifies by polynomial root counts
\[
 Z_0(m)-\frac{2p}{1+5m}
 \ge\frac{1}{1+G_m m(m+3)/D(m)}-\frac{2p}{1+5m}
 >\frac{1+G_m(1+m)L(m)}{5-G_m L(m)}.
\]
Consequently the X integral is bounded independently of T.
The other estimates imply integrability of u and H, and
$X=-\beta k a Q$ gives that of Q by the positive lower bound
on a. Its bounded derivative forces Q to zero at both ends.
Repeat the inequalities on the entire line without endpoint
errors to obtain $X=u=H=Q=0$ identically. The remaining rows
vanish by the transfer identities, the totals and the limiting
relation $\Delta c=u/J$. This contradicts normalization.

Together with 71, 78, 105 and 106, failures within a sufficiently
small common neighbourhood would therefore require $kE/F$ and
$R/E$ in compact positive ranges, with both $J/F$ and
$bEJ/((I+J)F)$ bounded below. No assertion about the numerical
width of the neighbourhood follows.

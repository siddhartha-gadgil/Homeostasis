# Weak transfer with independent nucleotide and removal speeds

**Theorem.** In [physical notation](04_execution_trace.md), fix
compact positive ranges for $B/A,C/D,F,O$ and positive lower
bounds on $A,D$. There is a common $\delta>0$ such that
\[
             \eta=\min(J,b(E+R)J/(I+J))<\delta
\]
implies global convergence, with the closed classification of 04.
This holds at every dilution rate for arbitrary remaining positive
rates and totals. In particular N has neither a lower nor an upper
restriction, and either nucleotide exchange can be arbitrarily fast.

This extends [78](78_uniform_transfer.md) and removes the exit
comparison from the slow-transfer conclusion of [122](122_slow_exit.md).
The lifetime of the removal complex and the two nucleotide speeds
can vary independently of the efficiency of phosphate transfer.

## Scales and estimates

Suppose failures with $\eta\to0$. Use the compact interior support
of [36](36_transverse.md) and adjoin the equilibrium for estimates.
Set $O=1$ by time scaling and $k=K=N+1$ by multiplying all
concentrations by the original $k/K$ (and adjusting b).
Pass to subsequences throughout, including for rates in the
extended half-line. Put
\[
 Z=h+a+z+t,\quad u=y+h,\quad j=Jc,\quad Q=\max Z,\qquad
 M=\max(\|\Delta Z\|_\infty,\|\Delta u\|_\infty)
\]
where deviations are from equilibrium. The c equation as in 78 gives
$j\le\eta E,\ |\Delta c|\le M,\ |\Delta j|\le\eta M$.
The shifted bound of [06](06_logarithm.md) gives
$y\le C_0(1+Q)$ since the closed set point in these units is
$ACF/(B(D+F))$. Here and below constants are uniform along the
sequence.

All individual sensor deviations are $O(M)$. Indeed apply the
three-row comparison of [98](98_fast_output_exchange.md) to
$\Delta h,\Delta(a+h),-\Delta t$, with extra loss m and
$\gamma=Ky_* /(K+m)=h_*/a_*$. This ratio is bounded if
$m\to0$ or $A\to\infty$, by
\[
 (1+m)h_*\le Ft_*,\quad t_*=\frac{Cz_*}{D+F+m},\quad
 (A+m)a_*+mh_*=Bz_* .
\]
In those cases absorb $mh_*\le mFt_* /(1+m)$ into $Bz_*$
with a fixed margin. Otherwise A,B are bounded and m bounded
below. In the order just given use weights $(1,1-\nu,1)$
with small fixed $\nu>0$ instead of the weights in 98. Applied
to these weights the homogeneous matrix gives
\[
 (-\nu Ky_*-ka-K-m,\ \nu(A+B+m)-m,\ -C\nu-D-F-m).
\]
These margins absorb the input coefficients $ka,B,C$ up to a
fixed factor. In particular $M>0$. The balances
\[
 Z'=j+mE-Ft-mZ,\qquad u'=j-h-mu                              \tag{1}
\]
on deviations at absolute maxima now bound m, and at maximum Z
give $mE=O(Q)$.

We will use the following elementary response estimate. For
the free rows $(a,z,t)$ let $M_0$ be the matrix of 78, with
reversible edges $A,B$ and $C,D$ and exit F. Its propagator
decays uniformly exponentially. Indeed a left weight with
$v_a-v_z=1/A,\ v_z-v_t=(1+B/A)/C$ and sufficiently large
constant $v_t$ has each drift at most $-1$ and is bounded
above and below. The entries of $\exp((M_0-m)t)$ also have
uniformly bounded total variation on the positive half-line:
symmetrize as in 78 by $\mathrm{diag}(1,B/A,BD/(AC))$, whose
condition number stays bounded, and expand into three decaying
exponentials. Consequently on complete bounded solutions
\[
 \|(a+h,z,t)\|_\infty\le C_1(\|h\|_\infty+\|j+mE\|_\infty)
\]
and the same holds on deviations. Indeed the input from h in
these rows is $-M_0 e_a h$, so the derivative kernel and m
times the propagator suffice.

If m stays bounded below, $u\le\eta E/m=o(Q)$ and $E=O(Q)$.
Thus $h=o(Q)$ and the response estimate shows the free sensor
rows are within $o(Q)$ of their values for constant input mE
and zero h. These have $a\asymp Q$ by the equilibrium ratios
and $Q\le E$. On deviations the h equation has damping
$K(1+a)+m$ and forcing $K(y_*\Delta a+a\Delta u)$.
Thus $\|\Delta h\|\le o(M)+\|\Delta u\|$ since $y_*=o(Q)$.
Freeze the factor $a/(1+a)$ at its constant reference value
$\rho$ up to $o(1)$ uniformly. Write $H=\Delta h/M,U=\Delta u/M$.
Then
\[
 H'=-(K(1+a)+m)H+K(1+a)(\rho U+o(1)),\qquad
 U'=-H-mU+o(1).
\]
If $K(1+Q)$ diverges, bounded $U'$ gives $H=\rho U+o(1)$
by comparison. Otherwise pass to a constant coefficient limit
on translates through maxima. The limiting matrix has negative
trace and positive determinant, so every bounded complete
solution vanishes. Either way $H,U=o(1)$, and the deviation
response estimate contradicts normalization. Hence $m\to0$.

## Positive active pool

Assume Q stays bounded below. Then $M=O(Q)$, so $\Delta j=o(Q)$.
Put $\epsilon=j_*+mE$. We have $\epsilon\asymp Q$.
The upper bound follows at equilibrium. If $\epsilon=o(Q)$,
translate to a maximum of Z and divide concentrations by Q.
By (1) the scaled Z tends to one on every fixed preceding
interval, and $\int t/Q\to0$ there. On interior subintervals
the t and z balances force $\int z/Q,\int a/Q\to0$.
For detail use smooth nonnegative cutoffs, first dividing the
t equation by C, then using $(z+t)'=Aa-Bz-Ft+j+mE-m(z+t)$
divided by A. Thus $h/Q$ tends to one in local integral,
impossible on arbitrarily long intervals by the boundedness
of $u/Q$ and (1). This proves the comparison. At equilibrium
$Ft_*=\epsilon-mZ_*$, whence $a_*\asymp Q$ by the preceding
ratios, and $y_*=O(1)$.

Normalize all deviations by M and take trajectories through
points attaining M. Denote the normalized rows of $a,h,u,y$
by $A_1,H,U,Y$. Thus $U=H+Y$ and $U'=-H+o(1)$. We justify
locally uniform compactness of all normalized rows next.

### Fast edges on the sensor path

Group the path $h,a,z,t$ into consecutive blocks, joining a,z
if A diverges and z,t if D diverges. Join h,a if K diverges
or Q diverges. Block totals in deviations divided by M are
uniformly Lipschitz since internal flows cancel and all other
edge coefficients on deviations are bounded. The same is true
of actual totals divided by Q. In particular if h,a are separate,
both Q and K are bounded.

For the linear edges internal to a block the stationary ratios
are $Aa=Bz,\ Cz=Dt$. If the block contains h,a with Q bounded
impose also $h=ay=a(u-h)$. The resulting internal concentrations
are uniquely determined by the total and u. Indeed the free
rows split in fixed fractions, and for free a fraction $\pi$
one solves $h=\pi(\mathrm{total}-h)(u-h)$ with slope of left
minus right at least one in the physical interval.
The solution and its first two derivatives with respect to the
inputs are uniformly bounded on bounded physical sets.
The instantaneous stationary deviations divided by M thus have
bounded derivatives by the mean value theorem and the input
bounds.

Here are tracking details. Use cumulative rows from the left
of each block, excluding the total. Each linear internal row
has derivative equal to its right rate times the next difference
minus its left rate times the previous difference, plus external
terms bounded on the scale under consideration. The h row has
internal derivative $K(a(u-h)-h)$. Subtract instantaneous
stationary rows, first for the actual concentrations when Q
is bounded. The internal error matrix is tridiagonal cooperative,
with the two endpoint conditions given by zero cumulative errors.
After division by the respective speeds $A,D,K$, the linear rows
are uniformly elliptic on this finite chain. The first row when
it is h has diagonal $-(1+y+\hat a)$ and right coefficient y,
where hats indicate instantaneous stationary values. There is
a common strict positive comparison vector along the subsequence:
on the linear rows take one plus a sufficiently small positive
multiple of the solution of the limiting discrete Dirichlet
problem with right side $-1$ and zero boundary values, setting
the h entry to one if present. This leaves strict margin in the
h row since y is bounded. Thus bounded forcing gives vanishing
error by comparison from the past. On normalized deviations use
$ay-a_*y_*=y\Delta a+a_*\Delta y$ and the same formula for
the stationary deviations (the equilibrium is stationary for
the fast binding equation up to dilution and external terms).
More explicitly subtract the fast fluxes of the instantaneous
stationary solutions at the current and equilibrium inputs,
both zero. The coefficient differences after dividing by K
are $o(1)$ because the actual concentrations track their
stationary values, including at equilibrium. They multiply
bounded normalized stationary deviations. This proves tracking
also after normalization. Blocks with linear edges alone use
the same argument directly on deviations even for unbounded Q.

For $Q\to\infty$ let W be the total of the block containing
h,a. Then
\[
                        h=\min(W,u)+o(Q).                     \tag{2}
\]
To verify the lower bound, fix $\delta>0$ and an endpoint
where $L=\min(W,u)-2\delta Q>0$. On a short preceding interval
of fixed length depending on $\delta$, both inputs are at
least $L+\delta Q$ by their scaled derivative bounds. Compare
the internal cumulative rows from below with the linear chain
started at zero, terminal total L, replacing the first equation
by
\[
        h_b'=K\delta Q(x_b-h_b)-KQ-C_2 Q
\]
where $x_b$ is its next cumulative row (possibly L), and using
the linear exchange equations with extra forcing $-C_2Q$ on
the other rows. Choose $C_2$ to dominate the external terms.
Every comparison row stays at most L by the upper constant
barrier. At a contact in the first row $u-h\ge\delta Q$ and
$h\le Q$, giving the required inequality since actual free
a is nonnegative. The other contacts use cooperativity.
The lower chain divided by Q approaches the constant $L/Q$
in every row to $o(1)$ on this interval: subtract that constant,
divide the rows by speeds $K\delta Q,A,D$ as applicable, and
the forcing relative to speed tends to zero. The limiting
normalized block has first row next minus current and the
remaining linear rows with fixed right endpoint. Its negative
is invertible with nonnegative inverse by the discrete maximum
principle (a maximum propagates to the fixed endpoint).
Use the solution with right side one for the negative matrix
as strict comparison weights. This proves the lower bound
after letting $\delta$ decrease. With h thus approximated by
a Lipschitz input on the Q scale, the linear internal rows
track their stationary fractions of $W-h$ to $o(Q)$ by the
same comparison.

If $M/Q$ stays bounded below, (2) gives compactness on the
deviation scale and $ay/Q^2=o(1)$ since $a\le W-h$.
If $M=o(Q)$, $a\asymp Q$ uniformly by $a_*\asymp Q$ and
the deviation bounds. In
\[
 H'=K(y_* A_1+aU-(1+a)H)-mH
\]
the bounded derivative of U then implies $H=U+o(1)$.
The linear internal rows again track their fractions on
deviations, by replacing H by U in their boundary data.
This completes compactness. The limits are Lipschitz, and
we take further subsequences so all fractions converge.

### Dissipation in the limit

The free rows satisfy exactly the linear system of 78 with
input $-e_a(H'+mH)$ plus $e_z\Delta j/M$, and diagonal loss m.
In the diagonal resolvent at a of $M_0-m$ write the weights
and decay rates as $r_i,\lambda_i$. The weights are nonnegative
and sum to one by symmetrization. Rates are bounded below by
the uniform decay estimate above. Pass to limits. A term with
diverging rate contributes zero to the response to $H'$ by
integration by parts and local uniform convergence of H. The
other input tends to zero. At least one finite rate has positive
limiting weight, since
$(-M_0)^{-1}_{aa}\ge1/A$ and in fact
$(-M_0)^{-1}_{aa}=1/A+(B/A)(1+D/F)/C$
by solving for a unit source. Thus on limiting complete paths
we have exactly (4) of 78 with the surviving terms:
\[
 A_1=-\sum r_i v_i',\quad v_i'=H-\lambda_i v_i,\quad
 A_1 H=-\mathcal S'-\sum r_i(v_i')^2,\quad
 \mathcal S=\tfrac12\sum r_i\lambda_i v_i^2 .
\]
All free rows vanish when H vanishes identically, by the
same response estimate and integration by parts.

Apply the energy argument of 78, with the following details
for varying K. At finite limiting Q take $d=\lim M$,
$a_0=\lim a_*>0,\ y_0=\lim y_*$, and $\beta=\lim 1/K$.
The limiting free output equation divided by K is
\[
       \beta Y'=(1-\beta)H-(a_0+d A_1)Y-y_0 A_1 .            \tag{3}
\]
This follows also for $\beta=0$ by integration. For $y_0>0$
put $v=y_0+dU,\ y=y_0+dY$. Then y stays positive uniformly:
for positive $\beta$ use positive limiting supply
$j_*\to a_0 y_0$ in the actual y equation, and for zero
$\beta$ use $u=(1+a)y$ and $u'=a_0 y_0-h$ in the limit,
so $u'\ge a_0 y_0-u$. At a minimum of v on the compact
translate closure, $H=0$ gives $v=y$ (for $d=0$ it is constant).
For $d>0$ set
\[
 \mathcal B=d^{-2}\{\beta(v\log(v/y)+y-v)
        +a_0 y_0((v-y_0)/y_0-\log(v/y_0))\}.
\]
Then (3) and $U'=-H$ give
\[
 A_1H-\mathcal B'=
 \left(\frac{a_0 y_0}{yv}+\frac{1-\beta}{y}\right)H^2+
 \frac{\beta}{d}H\log(v/y)\ge0 .
\]
At $d=0$ use $(\beta H^2+a_0 U^2)/(2y_0)$ with dissipation
$(1+a_0)H^2/y_0$. Thus $\mathcal S+\mathcal B$ decreases.
On forward and backward limit trajectories the surviving filter
forces H constant, hence zero by bounded U. Then $A_1=0$,
and (3) forces $Y=0$. Both limiting energies are zero, so
the entire trajectory vanishes as in 78. If $y_0=0,d>0$ use
$U,H,Y\ge0$ and the backward limit of decreasing U as in 78.
If both vanish, $\beta H'=a_0 U-(1+a_0)H$ with $U'=-H$
gives only the zero bounded complete solution even at $\beta=0$.

For infinite limiting Q and $M=o(Q)$ use $U=H$ directly.
Otherwise $\alpha=\lim a_*/M>0$ and (2) gives $Y\ge0$,
$A_1+\alpha\ge0$, $(A_1+\alpha)Y=0$. The piecewise linear
energy of 78,
$\mathcal B=\alpha\max(U,0)+L\max(-U,0)$ for $L>\sup|A_1|$,
gives $A_1H\ge\mathcal B'$ and $A_1=0$ forces $Y=0$.
In all cases this contradicts the normalized maximum at zero.

## Vanishing active pool

Suppose now $Q\to0$. We have $u,y=O(1)$ and $j=O(Q)$.
For the latter, first use (1) on $u-Z$ to get $mu=O(Q)$.
Then apply the joint maximum argument of
[121](121_rapid_growth.md) to $j,bpr-Ic$ with $mc\le mE=O(Q)$.
In particular $u'=O(Q)$. Put $\tau=Q+\eta$.

### A uniform estimate for binding inputs

In order $h,a,z,t$ let $\mathcal H$ be the sensor matrix with
transitions
\[
 h\xrightarrow{K(1+a)}a,\quad a\xrightarrow{Ky}h,\quad
 a\rightleftarrows z\rightleftarrows t
\]
using the physical rates on the last two edges, exit F at t
and common loss m. Here a and y in the rates are the actual
concentrations. The estimates also hold with $1+a$ replaced
by one, as needed for actual trajectories. Its propagator
$\Phi(t,s)$ decays uniformly exponentially: use the earlier
left weight with $v_h-v_a=1/K$ and now
$v_a-v_z=(1+\sup y)/A$, adjusting $v_z-v_t$ to
$(1+B(v_a-v_z))/C$ and increasing $v_t$ if necessary.
Each weighted column drift is at most $-1$.

For $e=e_h-e_a$ we also have
\[
                \int_{-\infty}^t K\|\Phi(t,s)e\|\,ds\le C_3 .  \tag{4}
\]
Indeed start a backward adjoint at t with any indicator of
an initial segment of the ordered path. Its coordinates remain
nonnegative and decreasing along the path. At a tie of adjacent
values the drift of the earlier minus the later in backward
time is nonnegative by nearest-neighbour transitions and exit
only at the right. The first coordinate decreases at speed
at least K times its difference from the second. Integration
gives the bound one for each indicator paired with the kernel.
These indicators span, proving (4). The integral over ages
exceeding L is exponentially small in L by factoring the
propagator at $t-L$. Hence (4) persists under a sufficiently
small exponential weight, and also for inputs $K e\wedge v$
to the second exterior power with bounded v, by propagating
the two factors. These bounds handle independent, arbitrarily
large K and nucleotide rates.

### An area maximum

Use the area equations (2) of [69](69_slow_area.md) with the
following precise changes. Scale the transfer tangent row by
$\sigma=J/\eta$, so $C_1=\sigma\delta c$. Write
\[
 L=I+J+m+b(r+p),\qquad g=\sigma br,\quad v=\sigma bp .
\]
Then $g+v\le L$ by the definition of $\eta$. The U row is
$\delta u$, the four sensor rows are denoted by P, and the
three equations are
\[
 U'=-mU+\eta C_1-P_h,\quad
 C_1'=-LC_1-g\mathbf1^\top P-vU,\quad
 P'=\mathcal H P+Ka e U+\eta e_z C_1 .
\]
Thus in 69 replace J outside L by $\eta$, H by $\mathcal H$
and $ae$ by $Ka e$. In its notation
$S=U\wedge C_1,V=U\wedge P,W=C_1\wedge P,T_{ij}=P_i\wedge P_j$.
Weight all areas by $\exp(\eta t/2)$. With initial norm B
and forward interval suprema, (4) gives
\[
\begin{aligned}
 \|V\|&\le C_4(B+\eta\|W\|+\|T\|+\eta\|S\|),\\
 \|W\|&\le C_4(B+\|T\|+\|V\|+Q\|S\|),\\
 \|T\|&\le C_4(B+Q\|V\|+\eta\|W\|).
\end{aligned}
\]
Indeed in the W equation the terms with $g,v$ are integrated
against the additional scalar damping L, and the terms in
$Ka$ in W and T cost $O(Q)$ by (4). Absorption gives (3)
of 69 with $\tau$ in place of its small parameter.

As in 69 take a first record normalized and oriented so that
$S(0)=1,S'(0)\ge0$, with $|S|\le1$ on expanding past intervals
and $B=o(\tau^2)$. This is possible by the transverse measure
of 36 since the positive weight makes the propagators unbounded
and the estimates control everything by S and B.
We have $V,W=O(\tau), T=O(\tau^2)$. From
\[
 S'=-(m+L-\eta/2)S+W_h-g\mathbf1^\top V
\]
and $L\ge J\ge\eta$, whenever $S\ge1/2$ we obtain
$S'\le-L/8+C_5\tau$ for late systems. Thus uniformly on
each fixed preceding interval $S=1+O(\tau)$ and
$\int L=O(\tau)$, by integrating backwards from zero.

### The sign at the record

Pass to limits on these past intervals. First $y=u-h$ tends
to a constant $y_0$ since $u'=O(Q)$. Also $(j+mE)/\tau$
tends to a nonnegative constant q. Indeed $J+m=O(\tau)$ by
the history estimate, and the flux bound above gives
$j'=J(bpr-Ic-j)-mj=O(\tau Q)$. If $\eta/\tau\to0$ then
$q>0$: in that case $|\Delta j|\le\eta M=o(Q)$ everywhere,
and uniform decay of the actual sensor matrix with forcing
$e_z(j+mE)$ implies $Q\le C_6\sup(j+mE)$.

It follows that $a/\tau$ tends to a constant $a_0\ge0$,
strictly positive if q is positive. For precision, on each
fixed past interval compare actual sensor concentrations
divided by $\tau$ to the stationary response at the current
rates with $y=y_0$, input q and no dilution. Its free rows
are $(-M_0)^{-1}e_z q$, in particular
$a=q (B/A)(1+D/F)/C$, and its h row is $y_0 a$.
These values stay bounded. The differences in forcing are
$o(1)$ plus $K e$ times $o(1)$, and the earlier initial
condition decays uniformly exponentially. Use (4), then
increase the length of the preceding interval.

Finally $W/\tau$ has limiting response $-a_0 e_h$.
Indeed its forcing from the binding reaction is
$-K e(a/\tau)S$, and $\mathcal H e_h=-K(1+a)e-me_h$.
Subtract the constant $-a_0 e_h$ and apply (4) again.
Terms with $L,g,v$ have vanishing integral on each fixed
past interval by the history estimate and the bounds on
$W/\tau,V/\tau,T/\tau$. Uniform exponential decay removes
the earlier initial condition. At zero we thus obtain
\[
 0\le S'(0)\le -(1-O(\tau))L(0)-m+\eta/2-\tau a_0+o(\tau).
\]
This is impossible if $\eta/\tau$ has positive limit since
$L(0)\ge\eta$, and otherwise $a_0>0$ gives the same
contradiction. This exhausts all scales.

The [symbolic checks](computations/verify_uniform_slow.py)
verify the output dissipation including the singular limit,
the inverse entry, the weighted column drifts, and preservation
of the adjoint order, together with the area equations from 78.

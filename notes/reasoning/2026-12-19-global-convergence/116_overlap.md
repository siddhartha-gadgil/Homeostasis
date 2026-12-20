# Fast nucleotide exchange with two dynamic complexes

**Theorem.** In [physical notation](04_execution_trace.md), fix
compact positive ranges for $B/A,C/D,F,J,O$. For all sufficiently
large $\min(A,D)$, there is global convergence for all
$I,N,b,k,E,R>0$ and $m\ge0$ subject only to
\[
              [J,I+J]\cap[O,N+O]\ne\varnothing .
\]
Use the closed classification of 04, with only the stationary
boundary exception above threshold. The threshold on nucleotide
exchange is uniform in the displayed free parameters.

Each complex has a rate of catalytic release and a total exit
rate before dilution. The condition says neither catalytic rate
exceeds the other complex's total exit rate. In particular equal
catalytic rates allow both dissociations to be arbitrarily slow.
The two binding reactions may have very different waiting times.
This extends [100](100_weighted_exchange.md) to a regime where
neither complex can be discarded by fast equilibration. See
also 100 and [64](64_turnover.md) for separate conclusions
outside the overlap region.

## The four-row area estimate

Let $d=\max(J,O)$, $\lambda=J/d$, $o=O/d$, $K=N+O$. Thus
$K,I+J\ge d$. In time scaled by d consider four tangent rows
\[
\begin{aligned}
 \dot X&=-S-(f/d)(X-H), & \dot U&=-S-oH,\\
 \dot H&=l(X-H)+w(U-H)-(K/d)H,\\
 \dot S&=g(\lambda X-S)+v(\lambda U-S)-((I+J)/d)S .
\end{aligned}                                                     \tag{1}
\]
An additional common loss $m/d$ is allowed. Here $f>0$ and
$l,w,g,v$ can be arbitrary locally bounded nonnegative continuous
functions. Use the norm of the six pair determinants in order
$XU,XH,XS,UH,US,HS$ given by the maximum absolute value of
the fifteen forms in the [integer certificate](computations/verify_overlap.py).
They include all coordinate forms.

**Lemma.** The norm is nonincreasing. No nonzero area solution
on a past half-line has its maximum norm at the right endpoint.
This also holds for the three-row system obtained by imposing
$S=\lambda X$ in the first three equations, with the norm induced
by this inclusion.

To prove this, take the base matrix
\[
                    B_o(X,U,H,S)=(-S,-S-oH,-H,-S).
\]
For $o=0,1$ each defining form composed with
$\mathrm{Id}+B_o^{[2]}/2$ is the midpoint of two signed forms
or zeros. The superscript denotes the additive compound.
Thus the step is nonexpansive for every $0\le o\le1$.
Seven row replacements are also nonexpansive on areas:
\[
              X\gets H,\quad H\gets X,U,0,\quad S\gets X,U,0 .
\]
Each pulls every form back to a signed form or zero. These
are the 30 midpoint and 105 replacement checks in the certificate.
If P is such a replacement then
$(P-\mathrm{Id})^{[2]}=\wedge^2P-\mathrm{Id}$ by rank one.
The same holds for replacing S by $\lambda X$ or $\lambda U$,
since the area map is affine in the replacement row.
Thus (1) without common loss is a sum of the base generator
and nonnegative multiples of replacement generators. Each
preserves the norm bound by the exponential series, hence so
does the sum by products of small steps. Common loss adds scalar
damping on areas.

Keep $f,K,I,J,O$ and dilution in the constant part, suppressing
only $l,w,g,v$. This constant evolution tends to zero on areas:
S and H decay, X decays by its equation, and U stays bounded.
On a long enough finite terminal interval its area operator
therefore has norm strictly below one. The full evolution is
the expected evolution with the four suppressed replacements
at independent inhomogeneous Poisson times, by conditioning on
the next short interval as in [63](63_copy.md). The probability
of no replacements is positive. This gives strict contraction
on that interval, proving the maximum assertion.

For the constrained version, project by $S\gets\lambda X$
after each short step starting in the subspace. Projection is
nonexpansive and the product limit solves precisely the reduced
linear equation, also on areas. With $l,w$ suppressed its constant
part again has decaying X and H and bounded U. The two remaining
replacements preserve the constraint, so the same strictness
argument applies.

## Reduction to bounded rates

Suppose there are failures as $A,D\to\infty$. Set $E=1$ by
concentration scaling. By 64, [65](65_catalytic.md) and 100 take
$I,b,m,N$ bounded after passage to a subsequence. Indeed the
fraction $\pi$ of 64 stays bounded below and $BD/(C+D)\to\infty$.
Take convergent subsequences of bounded rates and ratios.
Use the compact interior invariant support supplied by the
[basin boundary argument](36_transverse.md), including the
equilibrium separately when estimating concentrations. Write
\[
 Z=a+h+z+t,\quad u=y+h,\quad Q=\max Z,\qquad
 (\pi_a,\pi_z,\pi_t)=
 \frac{(B/A,1,C/(D+F))}{B/A+1+C/(D+F)},\quad f=F\pi_t .
\]
In particular $f$ stays in a compact positive range. As in
[99](99_exchange_area.md), integration of
$Z'=Jc-Ft+m(1-Z)$ over a future unit interval, using
$c'\ge-(I+J+m)c$, gives $c,m=O(Q)$. At maximal u,
$mu\le Jc$, so $Z',u'=O(Q)$. By [06](06_logarithm.md),
\[
                    y\le C_0(Z+1/k)                              \tag{2}
\]
for a fixed constant, since $K$ is bounded. In this note $O(Q)$
denotes order of magnitude.

## Bounded $kQ$

Then $ky,ka$ are bounded by (2), and $h'=O(Q)$, $k y'=O(1)$.
The actual nucleotide rows track
$a=\pi_a(Z-h)+o(Q)$ and $t=\pi_t(Z-h)+o(Q)$.
Indeed in coordinates $x=a+h,T=-t$ the equations are
\[
 x'=Ah-(A+B+m)x+BT+BZ,\qquad
 T'=Cx-(C+D+F+m)T-CZ .
\]
The homogeneous block is cooperative and has row sums
$-A-m,-D-F-m$. Its stationary formulas without m are
$x=h+\pi_a(Z-h)$ and $T=-\pi_t(Z-h)$.
Subtract them and use the bounded forcing of order Q.
Consequently $ka$ differs by $o(1)$ from a uniformly Lipschitz
function. The coefficient $v=bp/d$ is bounded and
$g=br/d$ satisfies $|g'|+|v'|\le C_1(1+g)$ by the free balances,
using $m(R-r)=m(u+c)=O(Q)$.

Use tangent rows $X=\delta Z,U=\delta u,H=\delta h,S=-\lambda\delta c$
and two residual rows obtained by subtracting the stationary
formulas just given from $\delta x,\delta T$ in variations.
Use the area record construction of [96](96_uniform_phosphorylation.md)
with the maximum of the lemma norm on slow pairs and the absolute
values of all remaining determinants. This norm is equivalent
to the ordinary maximum. In detail, weight by $\exp(\epsilon_n t)$
with $\epsilon_n\downarrow0$ in scaled time. The basin boundary
forces unbounded weighted area propagation for each fixed failure.
Translate arbitrarily late first records to zero, normalizing so
the norm is one at zero and at most one on expanding past intervals.

All pairs involving residuals vanish uniformly on compact past
intervals. Indeed their row equations have the stable block above
divided by d with all other coefficients bounded, since the
stationary formulas involve only X,H. Wedge against X,U,H first,
and take the pair of residuals (its fast diagonal is the trace).
All terms beyond the fast block are bounded by the record bound.
For pairs with S include the extra diagonal $-g-v-(I+J+m)/d$.
The unbounded forcing is g times already vanishing pairs,
absorbed by the same scalar damping as in 96 on slightly shorter
intervals. Thus the six remaining areas obey the additive compound
of (1), with common dilution and
\[
                  l=\pi_a ky/d,\qquad w=ka/d,
\]
up to uniformly vanishing additive errors. The transfer row is
exact. The weight adds only $o(1)$, and the slow norm tends to one
at zero.

If g stays bounded at zero, the derivative estimates bound it on
each compact past interval. Extract locally uniform limits of the
rates and areas. The lemma excludes this record. Otherwise pass
to $g\to\infty$ uniformly on compact past intervals by the same
derivative bound. For each of X,U,H wedged with $S-\lambda X$,
the equation is scalar damping at rate g plus bounded forcing,
so these pairs vanish. The other three pairs have bounded
derivatives. Their limit lifts to the six areas by $S=\lambda X$,
contradicting the constrained part of the lemma.

## Divergent $kQ$

Here (2) gives $u=O(Q)$. First,
\[
                     h=\min(Z,u)+o(Q).                            \tag{3}
\]
If at some endpoint both differences from h are at least
$\epsilon Q$, this persists with half the margin on a preceding
interval of fixed positive length since $h'\ge-(K+m)h$ and
$Z',u'=O(Q)$. On that interval $\int kay=O(Q)$ by the h balance,
so $\int a=O(1/k)=o(Q)$. The balance of $a+h$ gives
\[
            B\int z=A\int a+O(Q)
\]
and then the t equation gives $\int t=o(Q)$ since $C/D$ stays
bounded. This contradicts the lower bound on $Z-h$.
By (3) the stationary nucleotide formulas still hold to $o(Q)$:
replace h in the inputs by the Lipschitz minimum with derivative
$O(Q)$ almost everywhere. The row sums used above absorb the
input error $A\,o(Q)$ in the first row.

At a minimum of $Z-u$ we have
\[
                 0=Oh-Ft+m(1-Z+u).
\]
If this minimum were at most $-\epsilon Q$ then $h=Z+o(Q)$
and $t=o(Q)$ there. Hence $Z=o(Q)$, forcing $u=o(Q)$ by (2),
a contradiction. Thus $u-h=o(Q)$ everywhere.

For completeness pass to deviations as in the last part of 99.
Normalize them by $M=\max(\|\Delta Z\|_\infty,\|\Delta u\|_\infty)$
and now write X,U,H,P for the normalized deviations of $Z,u,h,c$.
If M were zero, the u balance would give $J\Delta c=O\Delta h$ in unscaled
deviations and the c balance with fixed pools forces c constant
by strict scalar decrease, hence equilibrium by [34](34_any_species.md).
The transfer equation gives $|P|\le1$ by comparison, using
$g_0=br,v_0=bp_*$ and
\[
              P'=-(I+J+m+g_0+v_0)P-g_0X-v_0U .
\]
We have $H=U+o(1)$ unless $M/Q\to0$, by the absolute estimate.
In the latter case $Z/Q\to1$ and $u=u_*+o(Q)$ uniformly.
The equilibrium satisfies $Z_*-h_*\ge c_2 Q$ for some $c_2>0$,
since otherwise $Oh_*\le Jc_*\le Ft_*=o(Q)$, impossible.
The tracking formulas now give $ka\to\infty$ uniformly and
$ky_*=(K+m)h_*/a_*$ bounded. In the normalized h equation
\[
          H'=ky_*(\Delta x/M-H)+ka(U-H)-(K+m)H
\]
the two nucleotide rows are bounded by $C_3(1+\|H\|_\infty)$
by their row comparison. Also $|U'|\le C_4(1+\|H\|_\infty)$.
At an absolute maximum of $H-U$ this gives
$\|H-U\|_\infty\le o(1)(1+\|H\|_\infty)$, proving the claim.

Finally X,U have bounded derivatives, so the nucleotide comparison
with U substituted for H yields $F\Delta t/M=f(X-U)+o(1)$.
The exact reduction at the end of 99 now applies:
$G=X-U$ satisfies $G'=OX-(O+f+m)G+o(1)$, and with
$\rho=f/(O+f),s=f(1-\rho)$,
\[
 W=X-\rho G,\qquad W'=JP-(s+m)W-s\rho G+o(1).
\]
The [last-reset estimate](98_fast_output_exchange.md) with extra
dilution as in 99 contradicts the normalized maximum one.
This exhausts the alternatives and proves the theorem.

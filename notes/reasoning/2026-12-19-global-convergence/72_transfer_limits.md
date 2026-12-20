# Large sensor with unrestricted transfer kinetics

Fix compact positive ranges for the seven rates $A,B,C,D,F,N,O$
of [71](71_small_pools.md) and an upper bound on $kR$. There
are constants $K<\infty$ and $\delta>0$ such that **any failure**
of global convergence with $kE\ge K$ requires
\[
 \boxed{bE,J\in[\delta,K],\quad I\le K,\quad
                m kE\le K,\qquad kR\ge\delta.}                 \tag{1}
\]
Use the [usual conclusions](04_execution_trace.md)
including the stationary exception in the closed case.
In particular sufficiently large sensor abundance works uniformly
when any one of $bE,J$ is sufficiently large or small, or I is
sufficiently large. The regulator total need not be bounded below.
This extends [12](12_large_enzyme.md), which fixed compact positive
ranges of b,I,J as well as the remaining rates and R.

The only remaining large-sensor limit has an explicit two-stage
transfer law. We give its equations and show that a failure would
require a nonconstant compact invariant set separated from every
equilibrium of this limiting system. In particular a local bifurcation
at a positive limiting equilibrium cannot cause failure.

## Scales and estimates

Scale amounts by k and divide b by k, so $k=1$ and $bE$ is
unchanged. By [71](71_small_pools.md) and [40](40_diameter.md)
we may take R in a compact positive range and m bounded above.
Consider failures with $E\to\infty$, passing to subsequences.
Use compact interior omega sets disjoint from the positive
equilibrium, and denote equilibrium quantities by stars.
Take limits of the seven rates and R. Put
\[
 B_0=mE,\quad L=bp_*+I+J+m,\qquad \lambda=Jbp_*/L,\qquad
                   4\lambda\le L.
\]
Use $x=(a+h,z,t)^\top$, $u=y+h$, $w=R-u=r+c$ and the matrices
$M,d,e$ of 71. Its exact cancellation of $Jc$ gives
\[
 (x-eu)'=(M-m\,\mathrm{Id})(x-eu)+(d+Oe)h+Me\,u+e B_0 .
                                                               \tag{2}
\]
Consequently $p\ge\kappa E$ for late members by 71, and
$a\ge\kappa B_0-K_1$ by the same positive resolvent formula.
Here and below constants denoted $K_i,\kappa$ may change.

If $B_0\to\infty$, use the final scalar inequality of 71 with
$U=u-u_*$ and $\nu=Oa_* /(a_*+N+O+m)$:
\[
 (m+\lambda+\nu)\|U\|
 \le 2\lambda\|r\Delta p/p_*\|
       +\frac{2O}{a_*+N+O+m}\|y\Delta a\|.
\]
Indeed $\Delta$ means deviation from equilibrium and the norms
are quadratic means for an invariant probability on the set.
Now the second complex equation of (2) in 71 gives
$\|\Delta h\|\le\|U\|+o(1)\|\Delta a\|$, and (2) above bounds
$\|\Delta a\|$ by $K_1(\|U\|+\|\Delta h\|)$. Likewise the first
complex equation bounds $\|\Delta c\|$ by
$\|U\|+O(E^{-1})\|\Delta p\|$. The enzyme total then bounds all
deviations by $K_2\|U\|$. Since $\nu$ stays bounded below, the
scalar inequality forces all deviations to vanish, a contradiction.

Thus take $B_0\to B_*\ge0$ finite, so $m\to0$. Now $x=O(1)$ and
$p=E-O(1)$ uniformly. Use $j=Jc$ for the flux. Then
\[
 w'=Oh-j+m(R-w),\qquad j'=L\{\lambda(w+\rho)-j\},
 \qquad \rho=r(p-p_*)/p_* .                                   \tag{3}
\]
In particular $j=O(\lambda)$ by integration from the past. For
differences between complete orbits, including equilibrium, the
product rule and totals give
\[
 |\Delta\rho|\le K_3 E^{-1}
       (|\Delta x|+|\Delta w|+|\Delta c|).
\]
Use past suprema on $t\le0$ weighted by $e^{\sigma t}$ for
$0\le\sigma\le L/2$. Since $\lambda/J\le1$, integration and
absorption give
\[
 \|\Delta c\|_-\le K_4(\|\Delta w\|_-+E^{-1}\|\Delta x\|_-),
 \qquad
 \|\Delta j\|_-\le K_4\lambda(\|\Delta w\|_-+E^{-1}\|\Delta x\|_-).
                                                               \tag{4}
\]

## Slow transfer

Suppose $\lambda\to0$. If $B_*>0$, the uniformly positive
forcing into z and the bounded loss rates in the transient
system of [69](69_slow_area.md) give a uniform positive lower
bound on a, first bounding z below and then a. On $(y,h)$ use
the transient system with transitions $y\to h$ at a and
$h\to y$ at N and exit O from h. It is uniformly exponentially
stable by the same path estimate as in 69, so $y,h=O(\lambda)$
from the input j. For differences its additional forcing has norm
bounded by $2y_2|\Delta a|$. By (4) with $\sigma=0$ its output
differences are bounded in past supremum by
$K_5\lambda(\|\Delta w\|_-+\|\Delta x\|_-)$.
Equation (2) bounds $\Delta x$ by the two output differences.
This forces equality with equilibrium.

Now take $B_*=0$ and set $\epsilon=B_0+\lambda$. For
$X=(a,z,t,h)$ the transient system of 69 gives
$|X|+|u'|=O(\epsilon)$. If $L/\epsilon\to\infty$ choose
$\sigma\to0$ with $\epsilon\ll\sigma\le L/2$, where the first
relation means $\epsilon/\sigma\to0$. The difference forcing
into X is bounded by $|\Delta j|+2a_2|\Delta u|$, using the
additional transition from h to a as in 69. Thus (4) yields
$\|\Delta X\|_-\le K_6\epsilon\|\Delta u\|_-$.
Integrate $u'=j-Oh-mu$ backwards, recalling $m\le\epsilon$:
\[
 \|\Delta u\|_-\le|\Delta u(0)|+
                K_7(\epsilon/\sigma)\|\Delta u\|_- .
\]
Projection to u has a Lipschitz inverse on the set, impossible
by the scalar uniqueness argument in 69.

It remains to treat $L=O(\epsilon)$. Apply the
[record area proof](69_slow_area.md) with two changes. Its
time-dependent loss is now
$\mathcal D=I+J+m+b(p+r)=(1+O(1/E))L$, and the exponential
weight on areas is $e^{Lt/4}$. All estimates (2)–(3) of 69 hold
with the present $\epsilon$, since $J\le L=O(\epsilon)$,
$a=O(\epsilon)$ and the weight exponent tends to zero. In that
proof only $a=O(\epsilon)$ and the bounded transient coefficients
are needed for these estimates. At the first record $S=1$ the
other areas obey $V,W=O(\epsilon)$, $T=O(\epsilon^2)$.
On fixed past intervals $S\to1$ since $|S'|=O(\epsilon)$.
Both u and c approach constants along a subsequence, using
$|u'|=O(\epsilon)$ and $|c'|\le K_8 L$ by bounded r,c and $bp=O(L)$.
Thus $X/\epsilon$ converges there to the constant transient
response to $e_z\lim((j+B_0)/\epsilon)$. Indeed $J/\epsilon$ is bounded and we
can take its limit too.

As in 69, $W_h(0)/\epsilon\to-a_0/(N+O)$ where
$a_0=\lim a/\epsilon\ge0$. At the record,
\[
 0\le S'(0)\le -(3/4+o(1))L+O W_h(0).
\]
If $L/\epsilon$ has positive limit this is impossible. Otherwise
$\lambda/\epsilon\to0$ and $B_0/\epsilon\to1$ so the transient
response gives $a_0>0$, again impossible. This exhausts slow transfer.


## The remaining transfer filters

Pass to $\lambda$ bounded below. Define
$l=1/\lambda$, $\tau=1/L$, with limits denoted by the same
symbols when unambiguous. Then $0\le\tau\le l/4$.
Use $z+w$ instead of z when taking limits. This removes j from
the z equation exactly. In the following limiting equations
write z for the recovered free concentration:
\[
 \begin{aligned}
 (a+h)'&=Bz-Aa,\quad
 (z+w)'=Aa-(B+C)z+Dt+Oh+B_*,\\
 t'&=Cz-(D+F)t,\qquad h'=a(R-w-h)-(N+O)h .
 \end{aligned}                                                  \tag{5}
\]
For $l>0$ append
\[
 w'=Oh-j,\qquad \tau j'=w/l-j,                                \tag{6}
\]
interpreting $\tau=0$ as $j=w/l$. For $l=0$ put $w=0$ and
$j=Oh$. All time derivatives in (5)–(6) use physical time.
The retained coordinates are $(a,z+w,t,h)$ and, when $l>0$, w,
and when $\tau>0$, j.

Here are details of the limit in the two singular cases. On
fixed past intervals and with a fixed sufficiently small positive
weight exponent $\sigma$, (4) holds whenever $L\to\infty$.
For $l>0$ and $\tau\to0$, w has uniformly bounded derivative
by (3). Thus $j-\lambda w\to0$ uniformly by (3).
For differences of complete trajectories one has
\[
 \|\Delta j-\lambda\Delta w\|_-
 \le K_9(E^{-1}+1/L)\| \Delta\text{(retained coordinates)}\|_- .
\]
Indeed use (4) to bound $\Delta w'$ by the retained differences
and integrate the exponential filter on $\Delta w$ by parts.
All weighted estimates here refer to the entire past.

For $\lambda\to\infty$ solve (3) for w with input $Oh+mR$
and error $\rho$. Its two operators, with $s$ denoting differentiation,
are
\[
 \frac{s+L}{(s+m)(s+L)+\lambda L},\qquad
 \frac{-\lambda L}{(s+m)(s+L)+\lambda L}.
\]
The weighted convolution norms are $O(1/\lambda)$ and $O(1)$,
respectively. Indeed the pole decay rates have sum $L+m$,
product $(m+\lambda)L$, real parts at least $\lambda/2$ for
late members, and modulus at most $2L$. For a direct bound let
$\alpha,\beta$ be these rates ordered by modulus. Then
$|\beta|\asymp L$, $|\alpha|\asymp\lambda$ and
$\Re\alpha,\Re\beta$ are at least half their moduli (for a
complex pair use $\lambda\le L/4$ and bounded m). Factor the
second transfer into two first-order filters and write the first
as $1/(s+\beta)+(L-\alpha)/((s+\alpha)(s+\beta))$.
This also covers a double pole. Consequently $w=o(1)$ uniformly
and, using (4) for c,
\[
 \|\Delta w\|_-\le K_{10}(\lambda^{-1}+E^{-1})
             \|\Delta\text{(retained coordinates)}\|_-
\]
by absorption and $z=(z+w)-w$.

Thus translated retained trajectories have subsequential limits
on compact intervals solving (5)–(6), by bounded derivatives and
the stated estimates. Moreover the difference of their vector
fields equals the difference of the limiting fields up to errors
of weighted norm $o(1)$ times the weighted retained difference
norm. In the regular case this follows directly from (3)–(4)
and boundedness of the coefficients. In the singular cases use
the preceding estimates in the smooth retained equations.
The same statements apply with weight exponent zero.

## Boundary and equilibrium

Free output in the limit is $y=R-w-h$. At $\tau>0$ the limiting
equations for w,j are precisely those of two nonnegative
compartments r,c with rates $bE\to P>0$, $I\to I_0\ge0$,
$J\to J_0>0$ after a subsequence. Indeed $p/E\to1$,
$P+I_0+J_0=1/\tau$ and $PJ_0=1/(l\tau)$. Thus $j=J_0c$.
At $\tau=0,l>0$ there is just one returning compartment w.
At $l=0$ there is none. In all cases $y'=j+Nh-ay$.
A zero of a,z,t,h,y or any retained return compartment on a
nonnegative complete limit forces $B_*=0$ and all coordinates
except y zero. This follows by following the zero production
terms backwards as in [12](12_large_enzyme.md). In particular
at $l=0$ a zero of z forces h zero by (5). The point in question
has $y=R$ and cannot have $y=0$.

At $B_*=0$ the limiting drift identity is
\[
 \mathcal W'=\frac O{N+O}a(y-s),\qquad
 \mathcal W=(1+\alpha)a+z+\frac D{D+F}t+
       (1+\alpha+O/(N+O))h+w ,
\]
where $\alpha=CF/(B(D+F))$ and $s=A\alpha(N+O)/O$.
For $R\le s$ this forces every bounded complete limit to be
the boundary point by considering the backward limit set.
For $R>s$ the point is excluded by $\mathcal W\ge R-s$
from the [shifted weight](06_logarithm.md) on the original
sets and at equilibrium. When $B_*>0$ the point is impossible
by (5).

In the boundary case the retained sets collapse to the origin.
The limiting linearization in $(a,z,t,h)$ and the individual
return compartments is irreducible Metzler. The positive row of
$\mathcal W$ times this matrix is nonpositive, strictly negative
in the a entry if $R<s$. Thus the linearization is Hurwitz
below threshold and has a single simple zero with stable
complement at threshold. Use a fixed small positive past weight
exponent below the stable gap (and below $L/2$ eventually).
The retained difference estimate after (6) bounds the stable
component by $o(1)$ times the full retained difference norm,
by integration from the past. Integrating the scalar component
backwards bounds its norm by its absolute terminal value plus
$o(1)$ times the full norm. As in 12 this makes the set a point
or a Lipschitz graph over a scalar, both impossible. For the
graph assertion the eliminated concentrations are unique given
the retained state on the set by (4) and the singular estimates.
Thus the projected field is Lipschitz for each fixed member.

In the positive case the limiting equilibrium is unique. Write
subscript 0 for equilibrium amounts and f for the return flux:
\[
 f=Oh_0=j_0,\quad w_0=lf,\quad Ft_0=f+B_*,\quad
 Aa_0=Bz_0,\quad Cz_0=(D+F)t_0,\quad
 y_0=s f/(f+B_*).
\]
Indeed $lf+f/O+y_0=R$ determines f by strict increase.


## No small oscillations in the positive case

Use physical time and ratios U,H,S,Y of a,h,j,y to their limiting
equilibrium values. Use a tilde to subtract one. Define
\[
 \bar a=a_0/f,\quad \bar z=z_0/f,\quad \bar t=t_0/f,\quad
 h_b=h_0/f,\quad y_b=y_0/f,\quad
 g=1+B_*/f,\quad q=A\bar a,\quad d_b=D\bar t,\quad
 \eta=1/(N+O).
\]
In this section s denotes differentiation or a complex frequency.
Set
\[
 \begin{aligned}
 P&=1+ls+l\tau s^2,\qquad W=l(1+\tau s),\\
 B_1&=\bar z s+g+d_b\bar t s/(\bar t s+d_b+g),\\
 D_1&=1/(\bar a s+q-q^2/(q+B_1)),\quad
 L_1=D_1 q/(q+B_1).
 \end{aligned}
\]
The exact linear relations on complete bounded limits are
\[
 \widetilde H=P\widetilde S,\quad
 (w-w_0)/f=W\widetilde S,\quad
 y_b\widetilde Y=-(h_bP+W)\widetilde S,\quad
 \widetilde U=L_1\widetilde S-h_bD_1 s\widetilde H .           \tag{7}
\]
The last follows from eliminating the nucleotide states as
in 12. The only remaining equation is $UY=H+\eta H'$.

A mode with $\Re s\ge0$ of the linearization at equilibrium
would have to satisfy
\[
 1+\eta s+h_b s D_1+(h_b+W/P)/y_b=L_1/P.                     \tag{8}
\]
Indeed all eliminations have stable denominators and zero H
amplitude would force all other amplitudes zero. As proved in 12,
$D_1$ is a positive mixture of $1/(s+\mu)$, $\mu>0$, and
$L_1$ has a nonnegative impulse response with mass $1/g$.
Thus $\Re(sD_1)\ge0$. The polynomial P factors into at most
two terms $1+\theta s$, $\theta>0$, since $\tau\le l/4$.
Also $W/P=1/(s+1/(l(1+\tau s)))$ for $l>0$, and is zero
otherwise. Hence the left side of (8) has real part strictly
above one, whereas the right side has modulus at most one.
This proves Hurwitz stability, including all finite two-stage
limits.

If the retained sets were to collapse to equilibrium, the
zero-weight difference estimate after (6) and the stable
linearization would force identical retained states by integration
from the past and absorption, impossible by (4). Otherwise take a
limit trajectory through points a fixed positive distance away.
Its backward limit set cannot contain the positive equilibrium,
since local stability would force the entire trajectory to equal
that equilibrium. Thus we have a compact invariant set disjoint
from equilibria in the positive limit system.

## Excluding all one-stage limits

When $\tau=0$ and $l>0$, the limiting equations are exactly the
positive limiting system in [12](12_large_enzyme.md) with the
return rate $1/l$. Its lower and upper estimates apply directly to
any invariant probability on the compact set just obtained, with
no approximation errors. They force $S=H=1$ almost surely, and
then all the other ratios equal one, impossible on this set.

When $l=0$, $S=H$ and $y_b(Y-1)=-h_b(H-1)$. By (7),
\[
 [\widetilde U\widetilde H]\le[\widetilde H^2]
\]
for invariant averages, since $L_1$ contracts the norm and
$[H D_1 H']\ge0$ by the first-order mixture. But
\[
 [\widetilde U\widetilde H]
 =[(H-1)(H/Y-1)]=[(1+h_b/y_b)(H-1)^2/Y] .
\]
The derivative term integrates to zero since Y depends only
on H. The coefficient exceeds one since $H>0$, again impossible.

Therefore every remaining subsequence has $0<\tau\le l/4$ and
finite positive l. The compactness conclusion (1) follows by
the rate identities after (6) and a diagonal contradiction.
In particular even $I\to\infty$ combined with a compensating
increase in both forward rates cannot yield a large-sensor
failure. The two-stage case with $I_0=0$ still requires attention,
as does the case $I_0>0$.

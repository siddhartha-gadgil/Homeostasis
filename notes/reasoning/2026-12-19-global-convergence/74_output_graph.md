# Arbitrary transfer kinetics with two large, separated protein pools

Keep $A,B,C,D,F,N,O$ in compact positive ranges in the
[physical notation](04_execution_trace.md). There is a common
finite K such that
\[
                  kR\ge K,\qquad E/R\ge K
\]
imply global convergence for **all** $b,I,J>0$ and all $m\ge0$.
Here R is total regulator and E total sensor. At positive growth
allow arbitrary nonnegative starts, and at zero impose the totals
and exclude the stationary boundary point above threshold.

The [earlier separation argument](45_two_pools.md) kept all rates
in compact positive ranges. The new result includes $bE$ finite,
arbitrarily large transfer dissociation and arbitrarily small
transfer catalysis, without comparing their scales. In particular,
together with [71](71_small_pools.md) and [72](72_transfer_limits.md),
a sequence of failures with $E/R\to\infty$ **must** have
$kR,bE,J$ in compact positive ranges and $I,m kE$ bounded above.
Only the finite two-stage limit of 72 remains in this direction.

## Bounds along a sequence of failures

Scale amounts by k, replacing b by $b/k$. Thus $k=1$.
Suppose $R,E/R\to\infty$ along failures. Dilution is bounded by
[40](40_diameter.md). Use compact interior omega sets disjoint
from equilibrium as in 72, also allowing the compact invariant
support of [36](36_transverse.md) for the area proof below.
Include the equilibrium in pointwise bounds. Write stars for
equilibrium, $\Delta$ for differences, and
\[
 x=(a+h,z,t)^\top,\quad u=y+h,\quad w=R-u,\quad j=Jc,\quad
 L=bp_*+I+J+m,\quad \lambda=Jbp_*/L,\quad B_0=mE .
\]
Constants may change from line to line but are uniform along
the sequence.

The cancellation of j in (2) of 72 gives $x=x_0+O(R)$ with
$x_0$ as in 71, so $p\ge\kappa E$ and
$a\ge\kappa B_0-O(R)$. If $B_0/R\to\infty$ the scalar argument
at the start of 72 still applies. In its two absorptions the
small factors are now $R/E$ and $R/(a_*+N+O+m)$, both tending
to zero, and $\nu$ stays bounded below. Hence assume
$B_0=O(R)$, so $m\to0$, $p=E-O(R)$.

Equations (3)–(4) of 72 hold with $E^{-1}$ in the estimates
replaced by $R/E$, because
\[
 \rho=r(p-p_*)/p_*,\qquad
 |\Delta\rho|\le K_1(R/E)(|\Delta x|+|\Delta w|+|\Delta c|).
\]
In particular $j=O(\lambda R)$ and for past supremum norms with
weight $e^{\sigma t}$, $0\le\sigma\le L/2$,
\[
 \|\Delta c\|_-\le K_2(\|\Delta u\|_-+(R/E)\|\Delta x\|_-),\quad
 \|\Delta j\|_-\le K_2\lambda(\|\Delta u\|_-+(R/E)\|\Delta x\|_-).
                                                               \tag{1}
\]
The flux estimate itself follows from $j'=L(\lambda(w+\rho)-j)$.

Take subsequential limits of the seven compact rates and
$\lambda\in[0,\infty]$. If $\lambda$ stays bounded below, then
$h_*,a_*\ge\kappa R$. Indeed
\[
 j_*=\lambda w_*=Oh_*+mu_*,\quad Ft_*=j_*+m(p_*+c_*),
 \quad Bz_*=(A+m)a_*+mh_*,\quad Cz_*=(D+F+m)t_* .
\]
These imply $h_*\le K_3 a_*$, hence $y_*=O(1)$ by the h balance.
Then $R=w_*+h_*+y_*$ gives the claim.

## A bound when $\lambda\to0$

Put $D_0=B_0+\lambda R=o(R)$. We claim
\[
                     u=O(1+D_0),\qquad x=O(1+D_0).              \tag{2}
\]
Take time zero at a maximum of u. Since $u'=j-Oh-mu$,
$h(0)=O(\lambda R)$ and $\int_{-T}^0 h\le K_4 T\lambda R$
for every $T>0$. In the stable x system of 71 with forcing
$d h+e(j+B_0)$, exponential integration from the past therefore
gives $x(0)=O(D_0)$ (sum over consecutive unit intervals).
The [shifted weight](06_logarithm.md) gives
$y(0)\le s_0+K_5\mathbf1^\top x(0)$, where $s_0$ is the closed
set point. This bounds u everywhere and then x by the same
stable system. In particular $j/(\lambda R)\to1$ uniformly,
since $w/R\to1$, $\rho/R\to0$ and the filter has mass one.
The equilibrium equations now give
\[
                    a_*\asymp D_0,\qquad y_*=O(1).
\]
Indeed $t_*,z_*\asymp D_0$ by $p_*/E\to1$ and $h_*\le K_3a_*$.

## The case of a diverging free sensor concentration at equilibrium

This covers $\lambda$ bounded below and also $\lambda\to0$
with $D_0\to\infty$. Write M for the largest absolute species
deviation from equilibrium on the set. Then $0<M=O(a_*)$ by
(1), the totals and the pointwise bounds. In the limiting equations we use deviations divided by M.

When $\lambda\to\infty$, (3) of 72 gives
$\sup|\Delta w|=o(M)$ by the two convolution bounds there,
with $\rho=O((R/E)M)$. Use $z+w$ rather than z. At finite
$\lambda$ we have $\sup|\Delta j|=O(M)$ and the normalized w
is uniformly Lipschitz. In all cases the normalized $a+h,z+w,t$
are uniformly Lipschitz by the balances. To recover free a and y
write
\[
 d_1=a-y-\delta,\qquad
 \delta=\begin{cases}w-w_*&\lambda\to\infty,\\0&\text{otherwise}.\end{cases}
\]
Thus $d_1=a+h-R+w_*$ in the first case and $|d_1'|=O(M)$
in both. Put $\phi(d)=(d+\sqrt{d^2+4a_*y_*})/2$ and
$e_1=a-\phi(d_1)$. Exactly
\[
 e_1'=-(y+\phi)e_1+\phi\delta+O(M)
\]
by the free a equation. Here $\phi=\phi(d_1)$ and the last
term includes $-\phi'd_1'$. At any absolute maximum on the invariant set with
$|e_1|\ge\epsilon M$ for fixed $\epsilon>0$, $y+\phi$ would
diverge. If M is bounded, $\phi=a_*+O(M)\to\infty$. If M
diverges, for positive $e_1$ use $y=\phi-d_1+e_1-\delta$
and for negative $e_1$ use $\phi\ge|e_1|$. As
$|\delta|=o(M)$ and $\phi\le y+\phi$, the derivative cannot
vanish there. Hence $e_1=o(M)$.

The [projection argument](45_two_pools.md) now supplies a
bounded Lipschitz whole-line limit through maximizers with free
a and y deviations respectively nondecreasing and nonincreasing
1-Lipschitz functions of their difference, vanishing at zero.
Write their limits as $a_b A_1,Y$ where $a_b>0$ is specified
below. This gives $A_1'Y'\le0$ almost everywhere and $A_1Y'$
has a bounded primitive depending on the difference alone.
Choose the starting point to maximize the absolute deviations
of $x,h,u$ over the set. This maximum is comparable to M by
(1) at weight zero and the totals. Thus the limit is nonzero
in the retained coordinates.


### A common multiplier for all three limits

Use limiting rates to set
\[
 t_b=1/F,\quad z_b=(D+F)/(CF),\quad q=B z_b,\quad
 a_b=q/A,\quad h_b=1/O,\quad d=D/F,\quad u_b=t_b/(1+d).
\]
Use $z_b Z_1,t_b T_1,h_b H_1$ for normalized deviations of
z,t,h. Put $Q=-Y$, so the deviation of u is $h_b H_1-Q$. With $s=\partial_t$
and j deviation denoted by S the limiting equations read
\[
 \begin{aligned}
 s(a_b A_1+h_b H_1)&=q(Z_1-A_1),\qquad Z_1=(1+u_b s)T_1,\\
 z_b s Z_1&=q(A_1-Z_1)+S-Z_1+d(T_1-Z_1),\\
                -sQ&=S-(1+h_b s)H_1 .
 \end{aligned}                                                 \tag{3}
\]
For $\lambda\to\infty$ the flux need not converge separately.
In this case $Q=h_bH_1$, and (3) holds with $S=H_1$ by adding
the balances of z and w before taking limits.
For positive finite limiting $\lambda$, put $l=\lim 1/\lambda$,
$\tau=\lim 1/L\le l/4$ and
\[
 P=1+ls+l\tau s^2,\qquad W=l(1+\tau s).
\]
Then $Q=(h_bP+W)S,\ H_1=PS$ by (3) of 72. Indeed the j
filter input converges locally uniformly on the normalized scale,
so its outputs converge by integration, including when $\tau=0$
by approximate identity. The same formulas hold with $l=\tau=0$
for infinite limiting $\lambda$. Finally for $\lambda\to0$
one has $S=0$ and $H_1=sQ/(1+h_b s)$.

In all cases put
\[
 T=1+u_b s,\qquad Z=(q+1+z_b s)T+d u_b s,\qquad
 \Delta=(a_b s+q)Z-q^2 T.
\]
The stable nucleotide subsystem yields
$\Delta A_1=qT S-h_b s Z H_1$. Thus $A_1$ is a proper stable
filter of Q. The denominator $h_bP+W$ when present is constant
or a stable polynomial of degree at most two.

The key is to pair
\[
                         -(q A_1+a_b A_1')Q' .                \tag{4}
\]
Its integral is bounded above by an endpoint difference on
every interval by the graph property, since $Y=-Q$.
On the other hand its Fourier symbol is positive at every
nonzero frequency. For the first two cases multiply by the
positive squared modulus of $\Delta(h_bP+W)$. The sign to
check at $s=\mathrm i\omega$ is then
\[
 -\Re\{(q+a_b s)(qT-h_b sPZ)
                 \overline{s(h_bP+W)\Delta}\}>0 .
\]
For $S=0$ the two factors before conjugation and inside it are
$-(q+a_b s)s^2Z$ and $s(1+h_b s)\Delta$, after dropping a
positive $h_b$.

The [exact check](computations/verify_output_graph.py) uses
$w_1=d u_b$, $l=4\tau+r_1$, $r_1\ge0$. In the finite case
the polynomial in $\omega^2$ has 17, 74, 109, 83, 33, 3
terms at degrees one through six. Six coefficients of monomials
in all variables are negative. For each $-c x^k$ the checker
allocates $x^i+\lceil c^2/4\rceil x^{2k-i}$ from available
positive terms. This dominates $c x^k$ by AM–GM. All remaining
terms are nonnegative and a positive term of degree one survives
even at $\tau=r_1=0$. The separate checks for zero l and for
$S=0$ use no pairings. In the latter case the low-frequency
order is four in $\omega$, not two.

### Excluding constant offsets

For a constant translate limit in the finite-l cases,
$A_1=Z_1=T_1=H_1=S=\xi$ and $Y=-(h_b+l)\xi$.
If the actual a along its approximating sequence stays above
a fixed fraction of $a_*$, the identity
\[
 |(\phi-d_1)-y_*|=y_*|\phi-a_*|/\phi
\]
gives $Y=0$ since $M=O(a_*)$ and $y_*=O(1)$. Otherwise
pass to $a/a_*\to0$. This requires M comparable to $a_*$
and $\xi<0$. In this case $a_*=O(R)$ and $M\asymp R$.
The steady balances give
\[
 \frac{a_*}{a_b}=j_*+mE+o(R),\quad
 \frac{z_*}{z_b}=\frac{t_*}{t_b}+o(R)=j_*+mE+o(R),\quad
 \frac{h_*}{h_b}=j_*+o(R)
\]
where the middle equality denotes agreement up to $o(R)$.
The same shift $M\xi$ in all four scaled concentrations
therefore forces $z,t,h=o(R)$ too by nonnegativity. But then
the shifted weight gives $y=o(R)$, contradicting $Y>0$.
For $S=0$ the constant balances force $H_1=Z_1=A_1=T_1=0$
directly, and the same $\phi$ formula gives $Y=0$.
Constant translate limits can be approximated by the original
trajectories by diagonal extraction, so these bounds apply to
every such limit.

Apply the [cutoff argument of 66](66_joint.md) with scalar
input Q. For clarity the symbol of (4) dominates a positive
multiple of $|s^2/(1+s)^j|^2$ for sufficiently large integer j,
using its low-frequency order, strict positivity off zero and
rationality. Truncate Q smoothly with unit transitions outside
$[-T,T]$. The stable proper filter and its derivative applied
to Q incur bounded integrated pairing error by exponential
memory and the bounded input and derivative. Plancherel and
Fatou give $s^2(1+s)^{-j}Q$ square integrable. This signal is
uniformly continuous (increase j if needed) and tends to zero
at both ends. All translate limits at either end have second
derivative of Q zero in distributions, hence constant Q by
boundedness. All retained signals are then constant by the
stable filters and are zero by the preceding argument.
Thus all retained signals decay at both ends. So do the
derivatives of the free difference by (3), and hence both free
derivatives in essential supremum by the Lipschitz graph.
The endpoint and truncation errors therefore vanish on repeating
the argument. The filtered second derivative is identically
zero, forcing the whole trajectory zero. This contradiction
settles the diverging-$a_*$ case.


## Bounded $D_0$ and vanishing $\lambda$

We now have bounded y by (2). The transient system on
$X=(a,z,t,h)$ of [69](69_slow_area.md), with forcing
$e_z(j+B_0)$, gives $X=O(D_0)$. Take limits of $D_0$ and
$\lambda R$. If $D_0$ has positive limit but $\lambda R\to0$,
the positive lower bound on the forcing gives a positive lower
bound on a by the paths through z and a. Thus $y,h=O(\lambda R)$
by the stable $(y,h)$ system of 72. In differences that system
is driven by $\Delta j$ and $y_2\Delta a$. By (1) and the
stable equation for $x-eu$ in 72, this forces all differences
to vanish, just as in the positive-source slow case there.

### A limiting positive constant return flux

Suppose $\lambda R\to j_0>0$. Then $j\to j_0$ uniformly by
(2) and the filter. Free y is bounded away from zero by the
equation $y'=j+Nh-(a+m)y$ and bounded a. Take invariant averages
on the sets, divided by the sum of mean squares of the deviations
of $x,h,u,c$ from equilibrium. This is positive by the totals.
Use brackets and the associated quadratic norm and write
$H=\Delta h,\ U=\Delta u$ (absolute deviations in this section).
We have $\|\Delta j\|=o(1)$ by the c filter in (1), also valid
in this norm by convolution. All derivatives of $x,h,u,y,a$
are bounded in norm by the equations. In particular
\[
                 U'=-OH+e_2,\qquad e_2=\Delta j-mU,
                 \qquad\|e_2\|=o(1).
\]
We also have $\sup |e_2|=o(1)$ without normalization.
Set $v=u-h_*=y+H$. At a minimum of u, $H=e_2/O$, so v is
bounded below by a positive constant. For any uniformly Lipschitz
function G on the range including $y_*$,
\[
                 [H(G(v)-G(y_*))]=o(1)
\]
by integrating a primitive in u.

Write $K_0=j_*+Nh_*$ and subtract equilibrium in the y equation:
\[
 \Delta a=K_0(1/y-1/y_*)+NH/y+\Delta j/y-(\log y)' .
\]
Pair with H. In the first term replace $1/y_*$ by $1/v$
at vanishing cost, leaving $K_0[H^2/(yv)]$. The derivative gives
\[
 -[H(\log y)']=[(U'-y')\log(y/y_*)]
             =-O[H\log(y/v)]+o(1)\ge-o(1).
\]
Thus $[\Delta a\,H]\ge\kappa\|H\|^2-o(1)$.
Conversely the linear nucleotide equations give
$\Delta a=-s D_a(s)H+o(1)$ in norm, where $s=\partial_t+m$
and $D_a$ is the a diagonal entry of $(s\,\mathrm{Id}-M_x)^{-1}$
for the transient matrix $M_x$ in 71. The other input is
$\Delta j$ through a stable filter. Diagonal symmetrization on
the path $a,z,t$ makes $D_a$ a positive mixture of first-order
resolvents, so $\Re(sD_a)\ge0$ and $[\Delta a\,H]\le o(1)$.
Hence H and then $\Delta x,\Delta a$ vanish in norm.
Pair $H'=y\Delta a+a_*U-(a_*+N+O+m)H$ with U and integrate by
parts to force $\|U\|\to0$ since $a_*$ stays positive. The c
filter gives $\|\Delta c\|\to0$, contradicting normalization.

### Both inputs tend to zero

Finally suppose $\epsilon=D_0\to0$. We have $X=O(\epsilon)$,
$|u'|=O(\epsilon)$ and $(j+B_0)/\epsilon\to1$ uniformly.
When $L/\epsilon\to\infty$, use (1) with
$\epsilon/\sigma\to0,\ \sigma\to0,\ \sigma\le L/2$.
The transient X difference estimate of 69, with extra rate
$a_2$ from h to a, yields
$\|\Delta X\|_-\le K_6\epsilon\|\Delta u\|_-$ since
$\lambda\le\epsilon$ eventually. Integrating the u difference
backwards gives
$\|\Delta u\|_-\le|\Delta u(0)|+o(1)\|\Delta u\|_-$.
This makes the set a Lipschitz graph over u, impossible by
scalar uniqueness as in 69.

If $L=O(\epsilon)$ apply the [record area argument](69_slow_area.md)
with weight $e^{Lt/4}$ as in 72. Indeed $J\le L$,
$\mathcal D=I+J+m+b(p+r)=(1+O(R/E))L$ and $br+bp\le\mathcal D$.
The estimates depend on the actual X and u and these rates,
not separately on the possibly large r,c. At a first record of
the weighted area S of the u,c rows, normalized to one as in 69,
the other areas have bounds $V,W=O(\epsilon)$,
$T=O(\epsilon^2)$. On fixed past intervals $S\to1$ and u
approaches a constant along a subsequence. We need no bound on
the variation of c because $(j+B_0)/\epsilon\to1$ already.
The bounded past limit of $X/\epsilon$ is the frozen transient
response to the constant unit input into z, so its a component
$a_0$ is positive. Equation (2) of 69 gives
$W_h(0)/\epsilon\to-a_0/(N+O)$ by the frozen response there.
Hence $0\le S'(0)\le-(3/4+o(1))L+O W_h(0)<0$, a contradiction.
This exhausts the parameter limits.

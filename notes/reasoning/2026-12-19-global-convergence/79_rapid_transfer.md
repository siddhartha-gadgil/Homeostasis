# Rapid phosphotransfer in regulator excess

Fix compact positive ranges for the seven first-order rates
$A,B,C,D,F,N,O$ in the [physical notation](04_execution_trace.md)
and any $0<\delta<1$. Put
\[
 \alpha=CF/(B(D+F)),\quad \beta=O/(N+O),\quad S=A\alpha/(k\beta).
\]
There are finite K and positive $\epsilon$ such that global
convergence holds if
\[
 \boxed{\quad S+(1+\alpha+\beta)E\le(1-\delta)R,\qquad
 J\ge K,\quad \frac{bRJ}{I+J}\ge K,\quad 0\le m\le\epsilon .\quad} \tag{1}
\]
Use arbitrary nonnegative starts at positive growth, and prescribed
totals with the stationary boundary exception at zero growth.
Here R is total OmpR. There is no separate restriction on I or
on the size of $kE$. In particular all seven rates may be unequal.
This treats the opposite end of the transfer speeds from
[78](78_uniform_transfer.md) with extra assumptions on dilution
and relative abundance. The new feature is that two different
dissipation estimates together cover all remaining rates in the
instantaneous transfer limit.

## Removing the transfer pair

Use E as concentration unit, so $E=1$ and b,k are multiplied
by the original E. Suppose (1) fails to suffice along a sequence
with both speeds diverging and $m\to0$. Take limits of the seven
rates. By [71](71_small_pools.md), k stays bounded below. Work
on compact interior omega sets in the prescribed class disjoint
from equilibrium, using [04](04_execution_trace.md) and local
stability. Include the positive equilibrium in uniform pointwise
estimates. The [shifted weight](06_logarithm.md) gives
\[
 y\le S+(1+\alpha)a+z+\tfrac{D}{D+F}t+(\alpha+\beta)h ,
 \qquad r=R-y-h-c\ge\delta R .
\]
Thus y is bounded. In this section letters denote actual
concentrations and derivatives use physical time.

Set $P=p+c$, $j=Jc$. Then $P'=Ft-j-mP$ and
$c'=brP-(br+I+J+m)c$. Freeze r at any $r_0$ between
$\delta R$ and R, write $B_0=br_0$, $L=B_0+I+J$ and
$\lambda=B_0J/L\to\infty$. With $s=\partial+m$ and
$D_0=s^2+Ls+B_0J$ the equations give
\[
 P=\frac{s+L}{D_0}Ft-\frac{B_0 J}{D_0}\frac{p(r-r_0)}{r_0}.
\]
The pole rates before adding m are positive, have sum L and
product $B_0J$, and are real since $L^2\ge4B_0J$. Both kernels
displayed before the subtraction are nonnegative. For the first,
split $s+L$ into a pole factor plus the other rate. Their masses
are at most $1/\lambda$ and 1. With $r_0=\delta R$ this proves
$P=O(1/\lambda)$. The p equation then gives
\[
 p\le \frac{F+I\sup P}{b\delta R+I+m}
       =O\left(\frac{I+J}{bRJ}\right).
\]
Indeed $L/(B_0J)=1/J+(I+J)/(B_0J)$ and
$I/(B_0+I)\le1$. Hence j is bounded by its stable equation
$j'=Jbrp-(I+J+m)j$.

Use invariant probability averages divided by the sum of mean
squares of the absolute deviations of $a,z,t,h,y,p,c$ from
equilibrium, positive by the totals. Write $\|\cdot\|$ for the
resulting quadratic norm and $\simeq$ for vanishing error in
this norm or in scalar pairings. Write $\Delta$ for deviations.
Then $\|\Delta r\|=O(1)$ by conservation. Freeze instead at
$r_*=r_0$ and subtract equilibrium. The same two kernels give
$\|\Delta P\|=o(1)$, and the c equation gives
$\|\Delta c\|+\|\Delta p\|=o(1)$. Also
\[
 \Delta j=\frac{B_0J}{D_0}\left(F\Delta t+
                      s(p\Delta r/r_0)\right),\qquad
                      \|\Delta j\|=O(1).
\]
Indeed the faster pole rate is at least $L/2$ so the slower
is at most $2\lambda$. Applying s to the slower unit-gain
filter costs at most twice its rate by subtracting a convolution
from the identity. Now $\lambda\sup p=O(1)$.
We only need $\Delta j\simeq F\Delta t$ in pairings with
bounded-norm tests whose derivatives have bounded norm, by
integration by parts in the P balance.

## Common linear relations

The limiting equilibrium amounts $a,z,t,h$ and flux f solve
\[
 Bz=Aa,\quad Cz=(D+F)t,\quad Ft=Oh=f,\quad a+z+t+h=1 .
\]
These follow by taking limits, and determine positive amounts
uniquely. In particular $k y_*\to A\alpha/\beta$. Use time f
times physical time from here onwards. Use $U,Z,T,H$ for
relative deviations of the four amounts from their actual
equilibrium values. Use $Y$ for the **absolute** free output
deviation. Write
\[
 q=Aa/f,\quad u=t/(1+D/F),\quad l=z+t,\quad
 D_1=q(U-Z),\quad X=zZ+tT .
\]
Subtracting equilibrium gives
\[
 \begin{aligned}
 aU+hH&\simeq-X,\qquad
 Y'+h_*H'\simeq T-H\quad\text{in derivative-tested pairings},\\
 zZ'&\simeq D_1+(1+D/F)(T-Z)
          \quad\text{in the same pairings},\qquad
 uT'\simeq Z-T .
 \end{aligned}
\]
In these equations $h_*$ is the actual equilibrium concentration.
For the z equation use $\Delta(z_{\rm actual}+P)$ in place of
$\Delta z_{\rm actual}$ to remove the derivative error exactly.
The equation for $a_* U+h_* H$ has derivative $-D_1+o(1)$ in
norm. These forms avoid assuming separate derivative bounds on
U and H when k diverges.

Replace Z,T by the stable response to U of the exact limiting
z,t equations. Their homogeneous matrix is Metzler with row
sums $-q/z,0$ and a path to the strict loss, so both outputs
are probability convolutions of U. The replacement errors in
norm vanish by the corrected z equation and stability. With
$s=\partial$ the filtered variables satisfy exactly
\[
 Z=(1+us)T,\quad X=(l+zus)T,\quad D_1=sX,\quad
 U=Z+D_1/q .                                                  \tag{2}
\]
Use filtered variables in (2) throughout. These identities
imply bounded norms through two derivatives of T.

## Diverging output association

If $k\to\infty$, apply the [projection](45_two_pools.md) to
$a_{\rm actual},y_{\rm actual}$. Their difference d has derivative
bounded in norm since the binding cancels and $\Delta j$ is
bounded in norm. With $\phi=(d+\sqrt{d^2+4a_*y_*})/2$,
$e=a_{\rm actual}-\phi$ satisfies
\[
 e'=-k(y_{\rm actual}+\phi)e/f+G,\qquad \|G\|=O(1).
\]
Indeed the other terms are linear deviations and $-\phi'(d)d'$.
The damping is at least $k\sqrt{a_*y_*}/f\to\infty$.
Pairing with e gives $\|e\|\to0$, whence $[U d']\to0$ by
integrating a primitive of $\phi(d)-a_*$. Here brackets mean
the normalized invariant average. Since $[UU']=0$, this gives
$[U Y']\to0$. To replace $\Delta j$ in this pairing use
$\phi(d)-a_*$ in place of $a_* U$ since its derivative has
bounded norm and $\Delta j$ has bounded norm. Consequently
\[
 0\simeq [U(T-H+D_1)]\simeq
             [UT]+[UD_1]+(a[U^2]+[UX])/h .
\]
At $v=\omega^2$ the symbol on T is the expression below at
$\beta=0$. It dominates a positive constant times $|U/T|^2$,
so $\|U\|\to0$ and (2) and the total force Z,T,H to vanish
in norm. Finally $\|Y\|\to0$ follows by pairing the exact y
difference equation with Y. The loss contains $k a_*Y/f$
and the other binding term is $k y_{\rm actual} a_*U/f$ with
bounded actual y. This contradicts normalization.

## Finite output association

Suppose k has a positive finite limit. Then $a_{\rm actual},z_{\rm actual},
t_{\rm actual},h_{\rm actual},y_{\rm actual}$ stay uniformly positive.
Indeed all five have bounded derivatives, and translating to any
putative zero yields a complete nonnegative trajectory of the
instantaneous model with $p=c=0$ and j replaced by $Ft_{\rm actual}$
in the integrated balances. At zero y the production terms force
t and h zero. At zero h either a or y vanishes. Zero a forces
z and h zero, zero z forces a and t zero, and zero t forces z
zero. All cases violate the sensor total.

Write $Y_r=Y/y_*$ and $V=(1+U)(1+Y_r)-1$. First derivatives of
the actual deviations are bounded pointwise and in norm, as is
$U''$ by the a equation and the first derivative bounds. We have
$V=H+\eta_* H'$ exactly with $\eta_*=f/(N+O+m)\to\eta=h\beta$.
Use two necessary inequalities.

### Derivative inequality

Apply the [logarithmic derivative identity (1) of 23](23_derivative.md)
to the positive ratios $1+U,1+H,1+Y_r$. It gives
\[
                  [(U+\eta U')Y']\le o(1).                   \tag{3}
\]
Here are details about errors in this use. Take the exact D in
that identity to be $-(a_*U+h_*H)'$. It equals the filtered
$D_1$ up to vanishing norm. In the term involving its derivative
integrate the error against $(U'/(1+U))'$ after integration by
parts, allowed by the bounds above. All other replacements use
bounded-norm multipliers, including $\log(1+U)$. Then
$[D_1\log(1+U)]\ge0$ by convexity since Z is a probability
convolution of U. The remaining derivative term has the required
sign by the squared difference and Jensen argument of 23 for
this same convolution. Constants pair to zero with $Y'$.

The multiplier in (3) has derivative bounded in norm, so
replace $Y'$ by $T-H+D_1+aU'$ in this pairing. Use (2) and
the sensor total. In the spectral measure of T the resulting
quadratic expression has symbol
\[
 \begin{aligned}
 Q(v)&=1-zu\,v/q+(1-\beta)B_1+
                 (a B_2+l+zu^2v)/h\\
     &\quad+h\beta\big((l-u-l/q)v+zu^2v^2+a v B_2\big),\\
 B_1&=tu\,v+v(l^2+z^2u^2v)/q,\\
 B_2&=1+u^2v+2tu\,v/q+v(l^2+z^2u^2v)/q^2 .
 \end{aligned}                                               \tag{4}
\]
Indeed $B_1,B_2$ represent $[UD_1],[U^2]$ and
$[U'X]=-[UD_1]$. One may use the spectral theorem for unitary
time shifts as in [76](76_cubic.md). All terms are integrable
since $U'$ has bounded norm. At $\beta=0$ the coefficient of v
is strictly positive since $zu<l^2$, and $Q/B_2$ is bounded
below by a positive constant, as used above.

If the coefficient of v is nonnegative, (3) forces U to vanish
in norm by (4), since the constant and higher coefficients are
positive. Equation (2) and the total force Z,T,H to vanish
as well. Pair $V=H+\eta_* H'$ with $Y_r$ and integrate by parts
to get $\|Y_r\|\to0$ using $V=Y_r+U(1+Y_r)$.
This contradicts normalization. Thus the coefficient must be
negative. Dropping positive terms and multiplying by $q/l^2$
gives the necessary condition
\[
             1-zu/l^2-\beta(1+h/l)+\beta(h/l)q(1-u/l)<0 .    \tag{5}
\]

### Reciprocal inequality

Here the filter needed in [11](11_kernel.md) is automatically
positive. Put $X_0=l+zus$, $U_0=1+us+sX_0/q$. Then
\[
 D_1\simeq(qh/a)(\mathcal K H-H),\qquad
 \mathcal K=\frac{a(1+us)+X_0}{aU_0+X_0}.
\]
Indeed use (2) and $aU+X\simeq-hH$ with the bounded stable
transfer $sX_0/(aU_0+X_0)$. The numerator root is
$-(a+l)/(u(a+z))$. There $X_0=at/(a+z)>0$ and the denominator
is negative. Thus two real negative denominator roots straddle
the numerator root. The impulse is a positive mixture of decaying
exponentials with total mass one. Since the actual complex amount
is at most E, the function $\log(1+H)-(h_*/E)H$ is increasing.
The supporting-line estimate in 11 gives
\[
 [D_1\log(1+H)]\le(h/E)[D_1H]+o(1)
                 \simeq -(a/E)[D_1U],
\]
using $[D_1 X]=0$. As in 11,
$[H'/(1+Y_r)]\le[(1+U)H'/(1+H)]$ by the exact binding identity.
Integration by parts in the latter expression and the a balance
give the upper bound $-[D_1U]/E+o(1)$.

Multiply the free output equation by $1/(1+Y_r)-1$. This
multiplier and its derivative have bounded norm, so j may again
be replaced. The balance inside the pairing is
$T+nH-(1+n)V$ with $n=N/O$. For the $H-V$ term use the
preceding derivative estimate and $H-V=-\eta_*H'$. For $T-V$
use the [square-root minorant of 10](10_reciprocal.md) with
$G(T)=f_1(1+T)-1$, where $f_1$ is the piecewise function there,
$0\le G'\le9/8$. This gives the lower bound
$2[(U-T)G(T)]-[UV]$. The filtered replacement in this expression
is valid by Lipschitz continuity. Since
$-[UV]\simeq(a[U^2]+[UX])/h+\beta[UD_1]$, we get
\[
  0\ge 2[(U-T)G(T)]+\gamma[UD_1]+
                (a[U^2]+[UX])/h-o(1),\qquad
  \gamma=\beta+(1-\beta)h/E .
\]
The first term is $-2zu[G'(T)(T')^2]/q$ by (2) and integration
by parts. By (4) and $[UX]=l[T^2]+zu^2[(T')^2]$, the same
contradiction as above follows unless
\[
                    \gamma+a/(hq)<(9/4)zu/l^2 .              \tag{6}
\]
Indeed even at equality the positive constant and degree-two
terms dominate a positive multiple of $B_2$ together.

## Overlap

Put $x=\sqrt{z/l}\in(0,1)$ and $w=a/(h+l)$. By (6),
$\beta<9/16$ since $zu/l^2\le1/4$. Hence (5) implies both
$\beta(1+h/l)>3/4$ and $1/q>1-u/l\ge x^2$. Consequently
\[
 \begin{aligned}
 \gamma+a/(hq)
 &\ge\beta+(1-\beta)\frac{h}{h+l}
                   \left(\frac1{1+w}+x^2w\right)\\
 &\ge\beta+(1-\beta)(1-4\beta/3)(2x-x^2)
       >\tfrac94 x^2(1-x^2) .
 \end{aligned}
\]
The middle bound uses AM–GM. For the strict inequality subtract
the right side to get a quadratic in $\beta$. For $0<x\le1/5$
the constant and linear coefficients are positive. On $[1/5,1]$
the discriminant is negative by an exact root count. The
[checker](computations/verify_rapid_transfer.py) verifies this
and the symbols in (4) after taking $l=1$ by rescaling the
amounts by l and frequency by its inverse. This contradicts
(6) because $u\le t$, proving (1).

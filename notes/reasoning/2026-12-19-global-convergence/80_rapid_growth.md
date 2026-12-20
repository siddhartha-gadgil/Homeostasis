# Rapid phosphotransfer in regulator excess at all growth rates

The [rapid-transfer theorem](79_rapid_transfer.md) holds with
**no upper bound on dilution**. More precisely, fix compact positive
ranges for $A,B,C,D,F,N,O$ and any $0<\delta<1$. For some finite
K depending only on these choices,
\[
 S+(1+\alpha+\beta)E\le(1-\delta)R,\qquad
               \min\{J,bRJ/(I+J)\}\ge K                       \tag{1}
\]
imply global convergence for every $m\ge0$, with the conventions of
79. Here S is the closed set point, $\alpha=CF/(B(D+F))$ and
$\beta=O/(N+O)$. No comparison of the two binding constants or
of the transfer dissociation and release rates is needed.

The key changes are to keep the derivative of the total amount
of free and bound output plus phosphorylated sensor, and to
retain the dilution term in the reciprocal estimate.

## Setup

Suppose failures occur with both speeds diverging. Use 79 to
exclude $m\to0$ and [40](40_diameter.md) to bound m above.
Pass to limits of the seven rates and positive dilution. Work
in the concentration unit $E=1$, scaling b,k accordingly. As
in 79, k stays bounded below and $r\ge\delta R$. Use its
normalized invariant average with absolute deviations, keeping
physical time initially. The entire transfer elimination in 79
through $\|\Delta j\|=O(1)$ is unchanged, since it was performed
with $s=\partial+m$. Thus $P=p+c$ vanishes uniformly, and
$\Delta P,\Delta p,\Delta c$ vanish in normalized norm.

Take limits of equilibrium concentrations, denoting them by
$a,z,t,h,y$. The steady balances give
\[
 Bz=Aa+m(a+h),\qquad Cz=(D+F+m)t,\qquad
 Ft=(O+m)h+my,\qquad a+z+t+h=1 .
\]
In particular $z,t>0$, since if z vanished then a,h would also
vanish. Also $h>0$, since otherwise $a,y>0$ would contradict
$k a_*y_*=(N+O+m)h_*$. When k stays bounded we have $a,y>0$.
When $k\to\infty$ either or both of a,y may vanish.

### Coordinates

For finite limiting k take time unit $1/f$, $f=Ft$, and divide
all physical rates including m by f below. Let U,Z,T,H denote
relative deviations of the four sensor concentrations using
their actual equilibrium values. Write $Y=\Delta y$ in absolute
amounts. Thus up to vanishing errors $\Delta a=aU,\Delta z=zZ,
\Delta t=tT,\Delta h=hH$. Put
\[
 b_0=Bz,\quad q=Aa,\quad l=z+t,\quad u=1/(D+F+m),\quad s=\partial .
\]
In these units $Ft=1$, $0<u<t$, $b_0=q+m(a+h)$.

For diverging k use physical time, and take instead **reference
scales** $a=1,\ t=1/F,\ z=(D+F+m)t/C$ in the formulas for
$U=\Delta a/a,Z=\Delta z/z,T=\Delta t/t,b_0,q,l,u$.
These a,z,t are only scales, with no equilibrium interpretation.
This also gives $Ft=1$ and $0<u<t$. Here we do not use H.

In both cases the z,t equations, correcting z by P as in 79,
permit replacement of Z,T by the stable linear response to U:
\[
 \begin{gathered}
 Z=(1+us)T,\qquad X=zZ+tT=(l+zus)T,\qquad
 qU=b_0 Z+(s+m)X,\\
 U=(r_0+r_1s+r_2s^2)T,\quad
 (r_0,r_1,r_2)=q^{-1}(b_0+ml,\ b_0u+l+mzu,\ zu).              \tag{2}
 \end{gathered}
\]
Indeed the system on the two absolute deviations has homogeneous
matrix with rows $(-B-C-m,D+F)$ and $(C,-D-F-m)$, transient
by the loss from z. Denote the filtered versions as in (2).
In particular $X_{\rm act}=\Delta z+\Delta t\simeq X$.
Both $sX_{\rm act}$ and $sX$ have bounded norms by the transfer
estimate and (2). The exact total gives
$\Delta h=-\Delta a-X_{\rm act}-\Delta P$. Adding the balances
for $y+h$ and P therefore yields
\[
 Y'=s\Delta a+sX_{\rm act}+
      \frac{s}{s+m}\big(F\Delta t+
                 O(\Delta a+X_{\rm act}+\Delta P)\big).       \tag{3}
\]
Here the coefficients in (3) are actual rates in the chosen time
unit. In particular $s/(s+m)$ is bounded uniformly as an operator
on the averaged norm and depends continuously on m near its
positive limit. Derivatives of concentration errors can be
replaced in pairings with bounded tests of bounded derivative
norm by integration by parts.

## Derivative estimate including dilution

For finite limiting k put $\eta=1/(N+O+m)$.
As in 79 the five actual concentrations stay uniformly positive.
For instance the limit z has positive supply from dilution,
forcing t and a positive, and the y source includes the positive
$Ft_{\rm actual}$ in the limit, forcing h positive as well.
Translation and compactness apply as in 79. Use the same
logarithmic derivative identity as in 79 with
$V=(1+U)(1+Y/y_*)-1=H+\eta_* H'$. The D in that identity is
$-(a_*U+h_*H)'$, now equal to
\[
                   D_1=sX=qU-b_0Z-mX
\]
up to vanishing error in norm by the $a+h$ equation.
The required convolution is $(b_0 Z+mX)/q$ on input U.
It is positive by the z,t response and has mass one by (2)
at zero. Thus the Jensen and integration by parts steps of 79
give $[(U+\eta U')Y']\le o(1)$. All first derivatives have
bounded norms and pointwise bounds, and so does $U''$.

For diverging k put $\eta=0$. Here $k\sqrt{a_*y_*}\to\infty$
by the positive limiting h. The projection argument of 79 gives
$[UY']\to0$, since $(\Delta a-Y)'$ has bounded norm by (3).
The approximation to U by $\phi(a_{\rm actual}-y_{\rm actual})-a_*$
has bounded derivative norm. Hence $sX_{\rm act}$ in this pairing
may be replaced by $sX$ by first replacing the multiplier, then
integrating by parts and restoring U. The $s\Delta a$ term pairs
to zero exactly.

For both branches put $L=aU+X$. In the pairing just obtained,
(3) now gives the response $s( T+(s+m+O)L)/(s+m)$.
For finite k the error in replacing $s\Delta a$ by $aU'$ is
small since $U'$ has bounded norm. At positive $v=\omega^2$
the symbol in the spectral measure of T is
$v Q(v)/(v+m^2)$ with
\[
 \begin{aligned}
 Q(v)&=(1+\eta m)(r_0-r_2v)-\eta r_1v+mr_1\\
 &\quad+(O+\eta m(m+O)+\eta v)(aB_2+B_3)
       +(1-\eta O+m(m+O)/v)B_1,\\
 B_1&=v(b_0ut+l^2+z^2u^2v)/q,\\
 B_2&=r_0^2+v((b_0u+mzu)^2+2b_0ut+l^2)/q^2+v^2r_2^2,\\
 B_3&=r_0 l+vzu^2(b_0+mz)/q .
 \end{aligned}                                                \tag{4}
\]
Indeed $B_1,B_2,B_3$ represent $[UD_1],[U^2],[UX]$.
The [symbolic check](computations/verify_rapid_growth.py) expands
the real part of $(1+\eta s)(1+m/s)U\overline{T+(s+m+O)L}$
per unit squared amplitude of T. At $\eta=0$ no derivative of
U is needed in the symbol calculation because $[UU']=0$.
All coefficients except possibly that of v are nonnegative
with strictly positive constant and degree-two coefficients.
Multiplying the coefficient of v by q gives at least
\[
 -zu-\eta l+\eta b_0(l-u)+\eta m(l^2-2zu)+(1-\eta O)l^2 .      \tag{5}
\]
In particular (5) is positive when $\eta=0$.

### Excluding arbitrarily slow deviations

If the coefficient of v is nonnegative, $Q\ge c B_2$ for
some $c>0$. The derivative pairing thus gives
$\|s(s+m)^{-1}U\|\to0$. Every fixed proper stable rational
filter of U now agrees in norm up to vanishing error with its
zero-frequency gain times U. Indeed the difference factors
through $s/(s+m)$ with bounded stable residual. This does not
require the invariant average to be ergodic.

It follows that $T\simeq U/r_0$, $X\simeq lU/r_0$.
Before differentiating, the exact balance giving (3) reads
\[
 Y=\Delta a+X_{\rm act}+(s+m)^{-1}
         (F\Delta t+O(\Delta a+X_{\rm act}+\Delta P)).
\]
Thus $Y\simeq c_y U$ with
$c_y=(1+O/m)(a+l/r_0)+1/(mr_0)>0$.
For diverging k, $[UY]\le o(1)$ since the two projected
concentrations are respectively increasing and decreasing
functions of their difference, and the projection passes through
the equilibrium with vanishing norm error. This forces U to
vanish in norm. For finite k, $H\simeq-(a+l/r_0)U/h$. Pairing
$V=H+\eta_*H'$ with U gives $[UV]\simeq[UH]$, since in the
derivative term U may be replaced by $m(s+m)^{-1}U$ and its
derivative then tends to zero in norm. But
$[UV]=[U^2(1+Y/y_*)]+[UY]/y_*$ forces the same conclusion.
All remaining deviations vanish by (2), conservation and the
transfer estimates, contradicting normalization.

## Reciprocal estimate including dilution

It remains to treat finite k with (5) negative. For the filter
giving the sign of $[D_1\log(1+H)]$, write $U_0=r_0+r_1s+r_2s^2$
and $X_0=l+zus$. As in 79,
\[
 D_1\simeq(qh/a)(\mathcal K H-H),\qquad
 \mathcal K=1-\frac{as X_0}{q(aU_0+X_0)} .
\]
The numerator over denominator $q(aU_0+X_0)$ is
$ab_0(1+us)+(q+am)X_0$. At its root $X_0>0$ since
$l>z$, and the denominator equals $asX_0<0$. Interlacing
again proves positivity and the mass is one. This gives
$[H'/(1+Y/y_*)]\le-[D_1U]/E+o(1)$ exactly as in 79.

Write $Y_r=Y/y_*$, $n=Nh$, $d=my$ in the chosen time unit.
In the pairing against $1/(1+Y_r)-1$, the free output equation
now contributes
\[
 T+nH-(1+n-d)V-dY_r=T-V+n(H-V)+d(V-Y_r),
\]
since $(N+O+m)h=1+n-d$. The last term is helpful because
\[
 (V-Y_r)(1/(1+Y_r)-1)=-UV+U^2(1+Y_r)\ge -UV .
\]
Indeed $-[UV]\simeq(a[U^2]+[UX]+\eta[UD_1])/h\ge-o(1)$ by
(2) and (4). Drop this extra contribution. Using 79 for the
other terms gives
\[
 0\ge 2[(U-T)G(T)]+\gamma[UD_1]+(a[U^2]+[UX])/h-o(1),
 \qquad \gamma=\eta/h+N h\eta/E .
\]
The filtered T is an average of U with mass $1/r_0\le1$
since $b_0\ge q$, so $1+T$ is nonnegative.
The first term is bounded below by
$-(9/4)r_2[(T')^2]$ since $r_0\ge1$, $T G(T)\ge0$
and $0\le G'\le9/8$. Thus (4) gives a contradiction unless
\[
                        \gamma+a/(hq)<(9/4)zu/l^2 .           \tag{6}
\]
Indeed if (6) fails the positive constant and quadratic terms
force U to vanish in norm, whence all deviations vanish by
(2) and the undifferentiated balance above.

## Overlap again

Put $\beta_1=\eta/h$. By (6), $\beta_1<9/16$. Also
$\gamma\ge\beta_1+(1-\beta_1)h/E$ since
$1-\beta_1=(Nh-my)\eta/h$.
The inequality $Oh\le1$ implies $\eta O\le\beta_1$.
Negativity of (5), $l^2\ge4zu$, and $b_0\ge q$ therefore give
\[
 1-zu/l^2-\beta_1(1+h/l)+\beta_1(h/l)q(1-u/l)<0 .
\]
This and (6) are excluded by the overlap argument of 79 with
$\beta_1$ in place of $\beta$. This proves (1).

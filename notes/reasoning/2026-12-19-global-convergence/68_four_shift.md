# Finite transfer at high regulator abundance

The [weighted test](67_weighted.md) assumed that $bR$ becomes large.
Here it can stay near a prescribed positive number $\xi$. The free
phosphorylated sensor then retains a positive share of the enzyme
pool. This adds a fourth filter stage. An extra term in the
dissipation estimate can now be negative.

## Result

Use the [physical rates](04_execution_trace.md), fixing E and all rates
except b. Let R denote total regulator. For $\xi>0$ define positive
limiting amounts and flux by
\[
 B_bz=A_ba,\quad C_bz=(D_b+F_b)t,\quad
 F_bt=J_bj=O_bh=f,\quad \xi p=(I_b+J_b)j,\quad
 kay=(N_b+O_b)h,\qquad a+z+t+p+j+h=E.
\]
Subscripts b mark first-order rates. Here j is transfer complex.
Write
\[
 q=A_ba/f,\quad d=D_bt/f,\quad i=I_bj/f,\quad
 \beta=O_b/(N_b+O_b),\quad l=z+t+p+j,\quad
 \gamma=\beta+(1-\beta)\frac{h-(l+a/q)/\beta}{E}.
\]
A sufficient test is
\[
 \boxed{\displaystyle
 \beta h\ge l+a/q,\qquad
 \frac{\gamma-27/32}{q}\ \ge\
 \frac{11}{10}\left(\frac34-\frac{2\gamma}3\right)+\frac{l}{27h}.}   \tag{1}
\]
There are $\epsilon>0$ and finite $R_0$ such that convergence holds
for $R\ge R_0$, $|bR-\xi|\le\epsilon$ and $0\le m\le\epsilon$.
Use arbitrary nonnegative starts at positive growth and prescribed
totals with the stationary boundary exception at zero growth.
For instance take $a=z=t=p=j=f=q=d=i=1$, $h=7$, $N_b/O_b=1/100$
and any $y>0$. Then $\xi=2$, $\beta=100/101$, $\gamma\ge\beta$,
and both inequalities are strict. No limit of rapid transfer is
required for this example.

## Limiting equations

Suppose failures occur with $R\to\infty$, $bR\to\xi$, $m\to0$.
As in [09](09_projection.md), the shifted weight bounds free output
uniformly on the interior omega sets and at equilibrium. Thus free
regulator is $R-O(1)$ and its product with b tends uniformly to
$\xi$. The seven remaining concentrations have uniformly bounded
derivatives. Limit complete trajectories satisfy the indicated
closed enzyme kinetics with transfer association replaced by
first-order conversion $p\to j$ at rate $\xi$, together with the
free output equation. The equilibria converge to the unique amounts
above by the balances. Free y and h stay uniformly positive on the
sets. Indeed a zero of y on a limit trajectory forces j and h zero,
then p, t, z and a zero. A zero of h forces y or a zero, and a zero
of a forces z and h, then t and j, then p zero. Each case violates
the enzyme total.

Write $U,Z,T,P,C,H,Y$ for deviations of the seven ratios to actual
equilibrium in order $a,z,t,p,j,h,y$. Use time f times physical
time and divide invariant averages by the sum of their mean squares,
positive by the totals and disjointness from equilibrium. Write
$\simeq$ for vanishing errors in this norm or in scalar identities.
The error from varying free regulator in the transfer flux tends to
zero in norm since its absolute deviation is the negative sum of
those in j,h,y and $b\to0$. Put $D=q(U-Z)$,
$V=(1+U)(1+Y)-1$, $x=zZ+tT+pP+jC$. Then
\[
 \begin{aligned}
 zZ'&\simeq D+C-Z+d(T-Z),& uT'&\simeq Z-T,\quad u=t/(1+d),\\
 pP'&\simeq T+iC-(1+i)P,& jC'&\simeq(1+i)(P-C),\\
 aU+x&\simeq-hH,& x'&\simeq D,\\
 aU'+hH'&\simeq-D,& yY'&\simeq C-H-hH'.
 \end{aligned}
\]
Exactly $\eta_*H'=V-H$ with $\eta_*=f/(N_b+O_b+m)\to\beta h$.
All derivatives displayed are bounded in normalized norm.

Replace the first four signals $Z,T,P,C$ by their bounded complete
linear response to U, redefining D and x accordingly. The homogeneous
matrix is irreducible Metzler with row sums nonpositive and one
strictly negative, hence stable. Convolution against its decaying
exponential makes all four changes and their first derivatives
negligible in norm. The replacement preserves nonnegative ratios.
Below the four equations and $x'=D$ are exact for the replacements.

## Quartic shift

Use $s=\partial$, $w=t-u$ and positive $b_1,b_2$ satisfying
$b_1+b_2=p+j$, $b_1b_2=pj/(1+i)$ (real by AM–GM). Define
\[
 T_0=(1+b_1s)(1+b_2s),\quad Z_0=(1+us)T_0,\quad
 B=zZ_0+tT_0+b_1+b_2+b_1b_2s ,
\]
\[
 M=a Z_0+B+(a/q)sB,\qquad
 F(s)=\frac{l/(a+l)-B/M}{s}=\frac{N(s)}{(a+l)M(s)} .
\]
Then $T=T_0 C,\ Z=Z_0 C,\ x=BC,\ D=sBC,\ MC\simeq-hH$.
The roots of M are stable. Indeed, on the six enzyme states
$a,z,t,p,j,h$ remove h and the binding and release involving h.
The remaining five states form an irreducible linear conservative
system. Its nonzero modes have zero total, and each root of M
produces such a mode by taking $C=1$, $P=1+js/(1+i)$,
$U=Z_0+sB/q$ and the other coordinates as above. Zero is excluded
by $M(0)=a+l$.

For $0<\rho\le1/(2(l+a/q))$, the four coefficients of
\[
 \Re\{N(\mathrm i\omega-\rho)M(-\mathrm i\omega-\rho)\}
\]
in $\omega^2$ are strictly positive. The
[exact checker](computations/verify_four_shift.py) writes
$1/\rho=2(l+a/q)+e$ and multiplies by $(1/\rho)^7$.
By symmetry take $b_1=b_2+\mathrm{gap}$. Put the larger of u,z
equal to the smaller plus a nonnegative difference. For $u\ge z$
the counts of positive terms in descending powers are
16,254, 42,792, 38,010 and 20,562. For $z\ge u$ they are
16,254, 38,874, 35,730 and 19,982. There are no negative terms and
each coefficient retains a term at zero differences and $e=0$.
Hence M has no zero throughout the swept strip. The shifted filter
is stable with positive real part, including at a slightly larger
shift by strictness.

## Dissipation

Use the [weighted convolution inequality and reciprocal calculation](67_weighted.md)
with the new B,M,F and $\rho=1/(2(l+a/q))$. Indeed $sB/M$ is
proper stable, so $D\simeq-hs(B/M)H$. Integration by parts gives
\[
 [D\log(1+H)]\simeq-h[H'(FH')/(1+H)],\quad
 [DH]\simeq-h[H'(FH')]\simeq-(a/h)[DU]
\]
using $[Dx]=0$. For $0\le\theta\le1-(l+a/q)/(\beta h)$ the weight
$1/(1+H)-\theta h_*/E$ grows at fractional rate at most
$1/(\eta_*(1-\theta))$, where $h_*$ is the actual equilibrium
amount. Thus the slightly enlarged shift gives
$[D\log(1+H)]\le-\theta(a/E)[DU]+o(1)$. At the upper endpoint
the reciprocal estimate of 67 yields
\[
 0\ge 2[(U-C)G(C)]+\gamma[UD]+[U(aU+x)]/h-o(1),
\]
with $G(v)=f_1(1+v)-1$ from [10](10_reciprocal.md), nondecreasing
and $9/8$-Lipschitz. One uses the actual C until after applying
the minorant, then changes it in the quadratic products by the norm
estimate.

Use the chain $C+D,Z,T,(1+b_2s)C,C$. Each successive difference
paired with G at the downstream value has nonnegative average.
For the first step use $C+D-Z=zZ'+d(Z-T)$ as in 67. For the rest
these are derivatives of primitives. The [chain inequality](20_nonlinear_filter.md)
applied to all four steps and to the last three gives
\[
 2[DG(C)]\ge-(27/32)\|D\|^2,\quad
 2[(Z-C)G(C)]\ge-(3/4)\|Z-C\|^2 .
\]
Also $[ZD]\ge[Z(Z-C)]\ge(2/3)\|Z-C\|^2$ by telescoping squared
norms over the last three steps.

Two frequency bounds finish the argument:
\[
 \|Z-C\|^2\le(11/10)\|D\|^2,\qquad
 [Zx]\ge l\|C\|^2-\frac{l}{27}\|D\|^2 .                     \tag{2}
\]
To verify them put $v=\omega^2$, $s=\mathrm i\omega$.
The polynomial
\[
 1+sB=(1+(z+t)s+zu s^2)T_0
\]
has four positive time constants by $t\ge u$. Their sum is l
and product $L=zub_1b_2$. With $S_k$ the elementary symmetric
functions of their squares,
\[
 |sB|^2=l^2 v+(S_2-2L)v^2+S_3v^3+L^2v^4
 \ge \max(l^2v,20Lv^2).
\]
Indeed $S_2\ge6L$ and $l\sqrt{S_3}\ge8L$ by AM–GM.
Since $sB=Z_0-1+zsZ_0+wsT_0$, the cross term of $Z_0-1$
with $zsZ_0$ is bounded below by $-2Lv^2$. That with $wsT_0$
is $2wv(u|T_0|^2+b_1+b_2)\ge0$. Hence
$|Z_0-1|^2\le|sB|^2+2Lv^2$. Direct expansion gives
\[
 \Re(Z_0\overline B)=l+z(|Z_0|^2-1)+w(|T_0|^2-1)-ub_1b_2v
 \ge l-(l/27)|sB|^2
\]
by $ub_1b_2\le l^3/27$. These polynomial inequalities pass to
normalized averages by integration by parts as in [23](23_derivative.md).

Finally $U=Z+D/q$ and $[Ux]=[Zx]$. Substitution of (2) gives
\[
 0\ge \frac{a\|U\|^2+l\|C\|^2}{h}
 +\left(\frac{\gamma-27/32}{q}
 -\frac{11}{10}\left(\frac34-\frac{2\gamma}3\right)
 -\frac{l}{27h}\right)\|D\|^2-o(1).
\]
By (1) U vanishes in norm, hence so do the four stable responses
and H by conservation. Pair the Y equation with Y using
$V=Y+(1+Y)U$ and bounded ratios to force Y to vanish as well.
This contradicts normalization.

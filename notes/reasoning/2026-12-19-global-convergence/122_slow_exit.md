# One exchange threshold down to vanishing transfer success

**Theorem.** Fix compact positive ranges for $B/A,C/D,F,O$ in
[physical notation](04_execution_trace.md). For sufficiently large
$\min(A,D)$ the system converges globally whenever
\[
                              I+J\ge O .
\]
There is no restriction on $J,N,b,k,E,R>0$ or growth $m\ge0$
beyond this exit condition. Retain the closed classification of 04.
Moreover, for every fixed $d_0>c_*$, where $c_*e^{1+c_*}=1$ and $c_*>0$, one can replace
the exit condition by $I+J\ge d_0 O$ when J is sufficiently small.

By [121](121_rapid_growth.md) it suffices to exclude failures
with $A,D\to\infty$, $J\to0$ and the relaxed exit condition.
Thus even arbitrarily inefficient transfer encounters are allowed
as long as the bound on the total exit rate holds. A complex
which rarely transfers phosphate can still release the reactants
rapidly. In contrast, the argument below needs a bound on how
long a transfer perturbation can persist.

## A growth bound for three variations

Set $O=E=1$ and $c=c_*\approx0.278465$ in this section only.
For a real pair define
\[
 B(U,Z)=\sup_{t\ge0} e^{-ct}|U-tZ|,\qquad
 D(X,U,H)=\max(|X|,|H|,B(U,X),B(U,H)).
\]
This is a norm since the coefficients are bounded and $t=0$
controls U. In particular $B(U,U)=|U|$ since the maximum
of $(t-1)e^{-ct}$ for $t\ge1$ occurs at $t=1+1/c$
and equals one. This choice accounts for the possible change
of sign when a variation is held constant during removal.

For $f,l,w\ge0$, $K\ge1$ the system
\[
 X'=-f(X-H),\quad U'=-H,\quad
 H'=l(X-H)+w(U-H)-KH                                      \tag{1}
\]
has upper norm derivative at most $cD$. The three copy
operations $X\gets H,H\gets X,H\gets U$ preserve the unit
ball by the preceding identity. Thus their generators
contribute nonpositively to each active supporting form.
It remains to consider $X'=0,U'=-H,H'=-KH$.
Use positive active forms by negating all coordinates if needed.
The coordinate forms X,H cannot increase. At an active
$U-tZ$ with the exponential weight and $t>0$, stationarity
in t gives $-Z=c(U-tZ)>0$. For $Z=X$ comparison with
$U-tH$ gives $-H\le-X$. For $Z=H$ the derivative
$-H+tKH$ is at most $-H$. Thus the claimed bound holds
for each active form. At $t=0$ use the right derivative
in t for $B(U,H)$ to obtain $-H\le cU$. The usual maximum
derivative rule applies since the weighted forms tend
uniformly to zero on bounded sets as t tends to infinity.

The same bound holds dropping H from the norm and imposing
$H=l_0 X+j_0 U$ in the first two equations with
$l_0,j_0\ge0,\ l_0+j_0\le1$. Indeed the lifted point has
the same norm by convexity, since $H$ is in the convex hull
of $0,X,U$. Every active form in the smaller norm remains
active and its derivative does not use $H'$.

The constant is sharp for the auxiliary estimate allowing
arbitrary copies and arbitrarily fast tracking. Start with
all three rows equal to one. Hold $H=X=1$ for time
$T=1+1/c$, so $U=1-T$, then copy U to H and H to X.
The norm in any coordinates has grown by $T-1=e^{cT}$.
The hold is a limit of (1) with $w=0,K=1$, fixed f and
$l\to\infty$ since $H-X$ is damped at rate $l+f+1$ with
bounded forcing. The two copies are successive short pulses
of w and f of diverging integral with the other coefficients
bounded. This sharpness statement is only for the auxiliary
family. It gives no instability claim for the chemical system.

## Reductions

Use the setup and equations of 121. All the pool bounds (2)
there hold: in the maximum estimate for L replace $mc$ by
$m=O(Q)$ since $c\le1$. Thus no division by small J is needed.
Normalized deviations X,U have bounded derivatives by
$|P|\le1$ and bounded $H,x,T$. Consequently the strong binding
case $kQ/K\to\infty$ is excluded exactly as in 121. The reset
estimate there needs no lower bound on J. Take $kQ/K$ bounded.

In tangent coordinates use $S=J\delta c$ and the five rows
$X,U,H,x,T$ of 121. Here
\[
 X'=S+FT-mX,\quad U'=S-H-mU,\quad
 S'=-(I+J+m+g+v)S-J(gX+vU),
 \quad g=br,\quad v=bp.
\]
The other three equations are (3) of 121. Use the area record
in these coordinates, all pair determinants bounded by one
on expanding past intervals, with one attaining one at zero.
As there the positive weight adds a scalar $o(1)$ to the area
equation. Write $L_s=I+J+m+g+v$. In a pair with S the
additional damping is $L_s$ and the input from differentiating
S beyond this damping is at most $J L_s$ in modulus.

## Elimination at the record

If K stays bounded, substitute in determinants
\[
                x=H+\pi_a(X-H),\qquad T=-\pi_t(X-H) .
\]
If K diverges, substitute also
\[
 H=l_0 X+j_0 U,\qquad
 (l_0,j_0)=\frac{(\pi_a ky,ka)}{K+m+\pi_a ky+ka}.
\]
All errors vanish uniformly on fixed compact past intervals.
Indeed take slow rows $X,U$ and also H for bounded K.
Subtract the displayed formulas after expressing their right
sides in slow rows only. In the divergent case freeze coefficients
on windows of length $\min(A,D,K)^{-1/2}$ as in 121, justified
by the pool bounds. The residual equations have the same
strictly contracting fast block as in 121 with forcing coefficients
$o(s_i)$ relative to each row speed $s_i$, since the derivatives
of the slow rows have bounded coefficients even in S.
Wedge first against slow rows. Against S there is additional
diagonal damping $L_s$ and extra forcing $O(J L_s)$ from the
S equation. The same weighted comparison works because the
total forcing is $o(s_i+L_s)$ uniformly. For residual pairs
apply the product weights as in 121. This gives all substitutions.

Write the vector of pairs with S first and each slow row second.
Its equation is (1), or the displayed two-row restriction, with
additional scalar damping $L_s+m$ and additive error
$o(1)+O(JL_s)$. Indeed terms S in the X,U equations drop out,
and for bounded K we use $l=\pi_a ky,w=ka,f=F\pi_t$.
The norm estimate therefore gives
\[
 D^+\le -(L_s+m-c_*)D+o(1)+C J L_s ,
\]
where $D^+$ denotes the upper right derivative of the norm.
Since $L_s\ge d_0>c_*$, the damping dominates a fixed positive
multiple of $L_s$. Integrate from an earlier time and then let
its distance grow to obtain vanishing of all these pairs.
The estimate holds even for unbounded association derivatives.

For bounded K the remaining three rows $(-X,U,H)$ therefore
obey on areas the uniformly contracting calculation of
[61](61_area.md) with $i=j=0$, up to vanishing errors.
For divergent K the remaining determinant $X\wedge U$ has
coefficient $-f(1-l_0)-j_0-2m$, uniformly negative since
$ky/K$ is bounded. In either case propagation from the past
forces all determinants to vanish at zero, contradicting
the record and proving the theorem.

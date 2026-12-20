# One exchange threshold down to vanishing transfer success

**Theorem.** Fix compact positive ranges for $B/A,C/D,F,O$ in
[physical notation](04_execution_trace.md). For sufficiently large
$\min(A,D)$ the system converges globally whenever
\[
                              I+J\ge O .
\]
There is no restriction on $J,N,b,k,E,R>0$ or growth $m\ge0$
beyond this exit condition. Retain the closed classification of 04.
Moreover, for every fixed $d_0>(\sqrt5-1)/2$ one can replace
the exit condition by $I+J\ge d_0 O$ when J is sufficiently small.

By [121](121_rapid_growth.md) it suffices to exclude failures
with $A,D\to\infty$, $J\to0$ and the relaxed exit condition.
Thus even arbitrarily inefficient transfer encounters are allowed
as long as the bound on the total exit rate holds. A complex
which rarely transfers phosphate can still release the reactants
rapidly. In contrast, the argument below needs a bound on how
long a transfer perturbation can persist.

## A growth bound for three variations

Set $O=E=1$ and write $\phi=(1+\sqrt5)/2$. Use the norm
\[
 D(X,U,H)=\max(|X|,|U|,|H|,|X-U|/\phi,|H-U|/\phi).
\]
For $f,l,w\ge0$, $K\ge1$ the system
\[
 X'=-f(X-H),\quad U'=-H,\quad
 H'=l(X-H)+w(U-H)-KH                                      \tag{1}
\]
has upper norm derivative at most $D/\phi$. On the positive
unit faces X and H cannot increase. At $U=1$ use
$-H\le\phi-1=1/\phi$. At $X-U=\phi$, $H\le X$ gives
$(X-U)'\le H\le1$. At $H-U=\phi$, $X\le H$ and $H>0$
give $(H-U)'\le0$. Apply negation for the opposite faces.
The corresponding bound holds on dropping H from the norm
and imposing $H=l_0 X+j_0 U$ in the first two equations,
for any $l_0,j_0\ge0$ with $l_0+j_0\le1$. Indeed H is in
the convex hull of $0,X,U$ so all the required inequalities
on H still hold. This bound concerns first variations and
will be applied to areas with one common factor.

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
 D^+\le -(L_s+m-1/\phi)D+o(1)+C J L_s ,
\]
where $D^+$ denotes the upper right derivative of the norm.
Since $L_s\ge d_0>1/\phi$, the damping dominates a fixed positive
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

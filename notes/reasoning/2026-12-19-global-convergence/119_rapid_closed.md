# Arbitrarily rapid catalytic transfer in the closed circuit

**Theorem.** At zero growth, fix compact positive ranges for
$B/A,C/D,F,O$ in [physical notation](04_execution_trace.md).
For all sufficiently large $\min(A,D,J)$ there is global convergence
for every $N,I,b,k,E,R>0$, with the boundary classification of 04.
There is no ordering of the three large rates, and no requirement
that the transfer complex dissociate rapidly. Combined with
[117](117_transfer_faster.md), this permits all $J\ge O$ with
one threshold on $\min(A,D)$.

## A uniform flux bound at two scales

Suppose failures as $A,D,J\to\infty$. Above the closed threshold
choose the compact interior support of [36](36_transverse.md),
and include the equilibrium separately for concentration bounds.
Use the units $O=E=1$ throughout. Write
\[
 Z=a+h+z+t,\quad u=y+h,\quad Q=\max Z,\quad
 M=\max(\|\Delta Z\|_\infty,\|\Delta u\|_\infty)
\]
with deviations from equilibrium. Use $\pi_a,\pi_t,f=F\pi_t$
as in [98](98_fast_output_exchange.md).
Write $K=N+1,\ \beta=1/K$. As there, use
$X,U,H,P,x,T$ for the deviations of $Z,u,h,c,a+h,-t$,
divided by M. The bound on the three rows $H,x,T$ of 98
applies uniformly because their comparison only uses X,U and
the bounded ratio $ky_*/K=f/\pi_a$. In particular $M>0$,
as in 98. The bound on their sizes does not use $J$.

To bound the derivatives of X,U independently of J put
\[
 j=Jc,\qquad L=j+j'/J=bpr-Ic .
\]
The [two fluxes](86_output_growth.md) satisfy
\[
 j'=J(L-j),\qquad
 L'=br(Ft-L)+bp(h-L)+I(j-L).
\]
For clarity these follow from $p'=Ft-L,r'=h-L$.
Both fluxes are between the joint minimum and maximum of the two
inputs $Ft,h$ on the compact support. At an extremum of j one has
$L=j$, and at a joint extremum in L use $br,bp>0$.
The same holds after subtraction of the common equilibrium flux
and division by M. Consequently
\[
 j,L,Z',u'=O(Q),\qquad JP,\ \Delta L/M,\ X',U'=O(1).          \tag{1}
\]
Order symbols here have uniform constants. This step avoids
any assumption on the ratio of transfer and nucleotide time scales.

## Two reductions using earlier estimates

Write $G=X-U$. We use the final contradiction of 98 whenever
\[
                  \|G\|\le(1-\rho)\|X\|+o(1),\quad
                  \rho=f/(1+f),                               \tag{2}
\]
with supremum norms. Indeed the corrected W equation there is
exact. The only change in its last-reset argument is that the
error $o(1) B_h$ in (3) there can no longer be bounded using
a uniform upper bound on J. Instead, the coefficient
$k_0=\max(\rho,1-\rho)(1-\rho)/(1-\rho+\rho^2)$ is uniformly
below one. Absorb this error into $k_0 B_h$ before applying
the two cases of the chord bound. The other errors remain
$o(1)(1-E_h)$ and the strict gap is unchanged.

If $K\to\infty$ then (2) follows exactly by freezing X,U at
a maximum of the shifted integrator as in 98. Their Lipschitz
bounds are now supplied by (1). This argument also allows
$J\to0$ when $K\to\infty$.

Take K bounded henceforth. If $kQ\to\infty$, the proof of
[116](116_overlap.md) under “Divergent $kQ$” applies, since
(1) gives all the absolute and normalized derivative bounds
on the two input pools, and $k y_*$ is bounded. In detail the
interval comparison gives $h=\min(Z,u)+o(Q)$, and the minimum
of $Z-u$ together with the shifted bound gives $u-h=o(Q)$.
If $M=o(Q)$, $Z_*-h_*$ is bounded below relative to Q by
$h_*=Jc_*=Ft_*$. Hence $ka\to\infty$ uniformly and maximizing
$|H-U|$ in the normalized h equation gives $H=U+o(1)$ also
in this case. Thus $G'=X-(1+f)G+o(1)$, which implies (2).

## The transfer graph at high association

Assume both K and $kQ$ bounded. Write $B_0=bJ/(I+J)$. Consider
first
\[
                    B_0(p_*+r_*+M)\to\infty .
\]
Since $B_0 pr=(JL+Ij)/(I+J)$, (1) gives
$B_0|pr-p_*r_*|=O(M)$. But
$\Delta p/M=-X-P,\ \Delta r/M=-U-P$ and $P=o(1)$.
Therefore
\[
                            XU\le o(1)                         \tag{3}
\]
uniformly. Otherwise both reactant deviations have the same
sign and magnitude at least $\epsilon M$. For positive deviations
the product increases by at least
$\epsilon M(p_*+r_*)+\epsilon^2 M^2$. For negative ones it
decreases by at least $\epsilon M(p_*+r_*)/2$, with both
equilibrium amounts at least $\epsilon M$. Both contradict
the flux bound.

In normalized deviations put
\[
 V=G+\beta H+\chi,\qquad
 \chi=\frac{CF}{B(D+F)}x+\frac{F}{D+F}T,\qquad
 \psi=f\left(\frac{x}{A}+\frac{1+B/A}{C}T\right).
\]
Then $\chi,\psi=o(1)$, and by 98
\[
 V'=\beta ka(U-H),\qquad (G+\psi)'=H-f(X-H).
\]
Here $ka$ is bounded, so V is uniformly Lipschitz. The corrected
second equation reads
\[
 (G+\psi)'=K(1+f)(V-G)-fX+o(1).                              \tag{4}
\]
At an absolute maximum of V we have $H=U$. By (3),
$\|V\|\le\|G\|+o(1)$, since $V=X-(1-\beta)U+o(1)$ there.
At an absolute maximum of $G+\psi$, (3) ensures that X has
the sign of G up to vanishing error, since $\|G\|\ge1-o(1)$.
Thus (4) gives the reverse inequality up to vanishing error.

Now translate to the maximum of $|V|$, reversing all deviation
signs together if necessary. There $G=\|G\|+o(1)$ and $U=o(1)$
by equality in the preceding bound and $\inf\beta>0$.
Indeed every subsequential limit with $XU\le0$ and
$X-(1-\beta)U=|X-U|>0$ has $U=0$. Thus X is bounded below by
a positive constant. By uniform Lipschitz bounds for V,G,X,
(4) is strictly negative with a uniform margin on a fixed short
preceding interval. This contradicts near-maximality of $G+\psi$.

## Bounded effective binding derivatives

It remains to take $B_0(p_*+r_*+M)$ bounded. The coefficients
$g=B_0r,\ v=B_0p$ are bounded with bounded derivatives by (1),
using $p'=Ft-L,r'=h-L$ and $B_0 M=O(1)$. Also $ka,ky$ are
bounded and $h',y'=O(Q)$ by the shifted bound and (1).
Use the area record of 116, with slow variations
$(X,U,H)=(\delta Z,\delta u,\delta h)$, two nucleotide
residuals as there and a sixth row $W=J\delta c$. This is an
invertible choice for each fixed system. The exact transfer row is
\[
 W'=(I+J)\big(-gX-vU-(1+(g+v)/J)W\big).
\]
Subtract the instantaneous value $-(gX+vU)/(1+(g+v)/J)$.
The residual has scalar damping at least J and bounded forcing
coefficients in the six rows since X,U have bounded derivative
coefficients in these coordinates. The nucleotide residuals
likewise have their two-row fast block and only bounded remaining
coefficients. On a normalized past record as in 116 all pairs
with any of these three residuals vanish: first wedge against
the slow rows, then use the sum of the fast diagonals for the
nucleotide pair and additional scalar damping for the mixed
fast pairs. All remaining terms are bounded.

In the three surviving rows this substitutes
$W=-gX-vU$ and $\delta a=\pi_a(X-H)$ with vanishing errors
on areas. In order $(-X,U,H)$ the resulting generator on rows is
precisely L of [61](61_area.md) with
$i=g,\ j=v,\ u=k\pi_a y,\ v_{\rm there}=ka$, and zero growth.
All rates in that calculation are uniformly bounded, with f
and O bounded below. Its area contraction on each unit interval
is uniform, excluding a nonzero bounded past area limit. Equivalently
apply its uniform exponential estimate directly on long fixed
intervals ending at the record, then send the interval length
to infinity. This exhausts all cases.

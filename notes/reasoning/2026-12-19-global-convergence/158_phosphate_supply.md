# Growth compared to effective phosphate supply alone

**Theorem.** In the physical notation of [04](04_execution_trace.md)
put
\[
 d=D+F,\qquad \theta=\frac C{C+d+m},\qquad q=\frac{FC}{d+m}.
\]
For arbitrary positive rates and totals every nonnegative start
converges to the unique equilibrium if
\[
                 m\ge4F\theta+2q(1+A/B).                       \tag{1}
\]
In particular $m\ge(6+2A/B)CF/(D+F)$ suffices.

There is no restriction on the association, dissociation or catalytic
rate of **either** protein complex. With the ADP exchange ratio
fixed, the simpler estimate only compares growth with ATP binding
times the probability that a bound ATP leads to phosphate addition
before dissociation in the closed model. Rapid ATP release can make
this product small even for large F. This complements
[157](157_two_rates.md), which may be better for slow ADP binding B.
For example with $A=B=C=F=1$, $D=999$, the simpler test gives
$m\ge0.008$ for every choice of the other six reaction rates and
both protein totals. No cellular parameters are inferred.

## Two bounded filters

On an omega set use $s=\partial+m$, $X=\Delta(a+h+z+t)$,
$x=\Delta(a+h)$, $T=\Delta t$ and $H=\Delta h$ as in 157.
Writing $P=(s+A+B)(s+C+d)-BC$, the two balances
\[
 (s+A+B)x+BT=AH+BX,\qquad Cx+(s+C+d)T=CX
\]
give
\[
 x=\frac{B(s+d)}P X+\frac{A(s+C+d)}P H,\qquad
 T=\frac{C(s+A)}P X-\frac{CA}P H .
\]
These convolution formulas are valid on bounded complete trajectories.
Factor $P=(s+\lambda)(s+\Lambda)$, where $0<\lambda<\Lambda$
and $\Lambda>\max(A+B,C+d)$ by the quadratic formula.
For $j=d,A$ the kernel of $(s+j)/P$ is nonnegative when
$j\ge\lambda$ by factoring it as
\[
       \frac1{s+\Lambda}\left(1+\frac{j-\lambda}{s+\lambda}\right).
\]
Then its integral is $(m+j)/P(m)$, at most $1/(m+A+B)$
for $j=d$ and $1/(m+C+d)$ for $j=A$ by expansion.
When $j<\lambda$ the same factorization bounds its absolute
integral by $2/(m+\Lambda)$. Both kernels multiplying H up to
sign are nonnegative with masses bounded by $A/(m+A)$ and
$\theta$, respectively, using
$P(m)=(m+A)(m+C+d)+B(m+d)$. Consequently
\[
 \|x\|\le\frac{2B}{m+A+B}\|X\|+\frac A{m+A}\|H\|,\qquad
 \|T\|\le\theta(2\|X\|+\|H\|)                                \tag{2}
\]
in the supremum norm.

## A maximum at the output reaction

Take $u_3=-\Delta p$, $u_4=X$, $u_5=X-\Delta y$,
$u_6=X-\Delta(y+h)$ as in [39](39_comparison.md).
Then $H=u_5-u_6$ and with $L=ky_*$, $\ell=ka$,
\[
 \begin{aligned}
 su_3 &= -br_*u_3+bp(u_6-u_3)+I(u_4-u_3)-FT,\\
 su_4 &= J(u_3-u_4)-FT,\\
 su_5 &= \ell(u_4-u_5)-(N+L)H+Lx-FT,\\
 su_6 &= O(u_5-u_6)-FT .
 \end{aligned}
\]
Normalize all deviations by the largest absolute value of these
four coordinates on the omega set. If zero, (2) already shows
that all deviations vanish. Otherwise $\|H\|\le2$ and
$f=F\|T\|\le4F\theta<m$ by (1). Only row five can attain
the maximum, since at a signed maximum all the mixing terms in
the other rows point inward. Reverse the signs of all deviations
if necessary to make $u_5=1$ at this point while keeping the
actual coefficients. The last row gives
$u_6\le(O+f)/(O+m)$ throughout. Thus $H\ge(m-f)/(O+m)$ at
the chosen point. There
\[
 m-f\le Lx-(N+L)H,\qquad
 m-f\le (O+m)\rho\|x\|,\qquad
 \rho=\frac{L}{N+O+m+L}=\frac{h_*}{a_*+h_*}.
\]
The equilibrium identities $Bz_*=(A+m)a_*+mh_*$,
$t_*=Cz_* /(d+m)$ and $Ft_*\ge(O+m)h_*$ imply
\[
 (O+m)\rho\le (q/B)[A(1-\rho)+m].
\]
Substitution in (2) gives
\[
 m-f\le 2q\left(\frac{A+m}{A+B+m}+\frac AB\right)
      < 2q(1+A/B),
\]
contradicting (1). This proves the theorem.

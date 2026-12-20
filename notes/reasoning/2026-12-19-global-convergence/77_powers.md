# Sharing the error between two fractional powers

Under the six equal rates of [76](76_cubic.md), the two-stage
limit is also excluded in the following rows. Require both bounds
in a row and the original $\tau\le l/4$.

| Return time l | Upper bound on $1/\tau$ |
|---|---|
| 30 through 40 | 0.14 |
| 40 through 50 | 0.10 |
| 50 through 60 | 0.08 |

In particular the equal-stage limit $\tau=l/4$ is covered all the
way from 12 through 60 by 76 and this result. The same finite
convergence consequence as in 76 holds by imposing the row on
$l=(bE+I+J)/(JbE)$ and $1/\tau=bE+I+J$ in physical notation.
There is no restriction on the limiting value of g or the abundance
of regulator. As before take N in a compact positive range for the
finite conclusion.

## General criterion

Use the notation of 76. The identity for any $0<p\le1$ is
\[
              [V'Y^p]=\frac{p}{p+1}[U'Y^{p+1}].
\]
Consider a transfer
\[
 JZ=-d_2 Z''+d_1 Z'+\int_0^\infty K(t)(Z-Z_{-t})\,dt
\]
with $d_2\ge0$, real integrable kernel, and write
$N_J(\omega)=\int K_-(t)(1-\cos\omega t)\,dt$.
For any $m>0$, $[Y^m JY]\ge0$ follows from
\[
 \Re J(i\omega)\ge
       \left(\max(m,1/m)-1\right)N_J(\omega).                  \tag{1}
\]
Strict inequality off zero gives strict pairing for signals with
nonzero spectral mass off zero. To see this put $u=\min(1,m)$,
$v=\max(1,m)$, $r=(1+m)/2$. For nonnegative x,z,
\[
 u(z^r-x^r)^2\le z^{m+1}-x^{m+1}-(m+1)x^m(z-x)
                          \le v(z^r-x^r)^2 .
\]
After division by $x^{m+1}$, put $t=z/x$. The difference between
the middle and the square with coefficient one is
$2(t^r-1-r(t-1))$. The square with coefficient m minus the
middle is $2mt((r/m)+(1-r/m)t^m-t^{r-1})$.
Both have the sign of $m-1$ by convexity or concavity of powers
(the second uses the exponent $(r-1)/m$ on $t^m$).
Extend to zeros by continuity.

Argue as in 76, now with the spectral measure of $Y^r$.
The kernel contributes at least the integral of
$2(u(\Re J-d_2\omega^2)-(v-u)N_J)/(1+m)$.
Integration by parts gives a further
$4md_2[( (Y^r)' )^2]/(1+m)^2$, sufficient because
$2m/(1+m)\ge u$. This proves (1). All signals used here are
bounded away from zero on the compact invariant set.

Take $J_U=sG$ and $J_V=-s\mathcal F$. Since $U'=-y_b J_U Y$
and $V'=y_b J_V Y$, it suffices to prove, off zero,
\[
 \Re J_U\ge p N_{J_U},\qquad
 \Re J_V>(1/p-1)N_{J_V}.                                      \tag{2}
\]
The zero frequency inequalities are automatic. We use $p=1/3$.

## Output side

As in the certificate of 76 put $a=1/l$, $b=1/\tau$ locally,
so $4a\le b\le.14$. Write
$B=(s+1)(s+b)+ab=(s+x)(s+y)$, $b<x<.15<y<1$ by signs.
Then $x-b=ab/(1-x)\le .14^2/(4\cdot .85)$, so $y-x>.83$.
The transfer $\mathcal F$ is affine in $\beta$ and the negative
part of its corresponding kernel is convex. Check the endpoints,
writing $v=\omega^2>0$.

* At $\beta=0$, $\mathcal F=1-(s+b)/B$. The kernel of $J_V$
  is bounded below by $-x(x-b)e^{-xt}/(y-x)$ by partial fractions.
  Thus $N_{J_V}\le (x-b)v/((y-x)(v+x^2))$. Meanwhile
  $\Re J_V=v(v+b^2-ab)/((v+x^2)(v+y^2))$.
  The ratio $(v+b^2-ab)/(v+y^2)$ is at least $3b^2/4$,
  whereas $2(x-b)/(y-x)\le b^2/(2\cdot.85\cdot.83)<3b^2/4$.
* At $\beta=1$, $\mathcal F=s+ab/B$. The kernel is bounded
  below by $-xab e^{-xt}/(y-x)$. Thus
  $2N_{J_V}/v\le 2ab/((y-x)x^2)\le 1/(2\cdot.83)$.
  Also $\Re J_V/v=1-ab(1+b)/((v+x^2)(v+y^2))\ge1-1.14/4$,
  strictly larger.

## Sensor side

Use the [same exact checker](computations/verify_cubic.py) as in
76 with $d=1/4$. The last three calls certify the kernel lower
bound $gK(t)\ge-3c e^{-dt}$ and the frequency bound
$g\Re J_U\ge c v/(d(d^2+v))$ with $20000c=36,34,36$ respectively.
The recurrence uses 30, 52 and 64 steps. The upper bounds for
the slow pole x are .150, .112 and .084 on the three rectangles
by the sign of B at the negative bound. This proves the first
inequality of (2) and completes the argument.

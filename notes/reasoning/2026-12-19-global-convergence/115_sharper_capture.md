# A five-sevenths allocation bound with finite capture

**Theorem.** In [114](114_finite_reservoir.md) replace the allocation
hypothesis by
\[
                 a\ge(5/2)l,\qquad l=z+t+p+j .
\]
Thus with the fixed data there, convergence holds for sufficiently
large regulator total R, capture rate $bR$ sufficiently close to its
specified positive limit, and sufficiently small growth including
zero. The closed case has the same boundary exception. The limiting
ADP-bound sensor need only occupy five sevenths of sensor outside
the removal complex. The waiting time of free EnvZ-P still enters
the test through p. No measured occupancy or abundance threshold
is assumed here.

Use the notation of [68](68_four_shift.md) and 114. The
[exact checker](computations/verify_sharper_capture.py) verifies
the polynomial, exponential and endpoint bounds below.

## A larger shift

For the quartic M and numerator N in 68 one can take
\[
        1/\rho=2l+\frac{al}{q(a+l)}
\]
in the positive-real argument. Indeed with $\alpha=a/l$, $r=a/q$,
put $R_0=(2l+e)(1+\alpha)+r$ for arbitrary $e\ge0$.
Evaluate M and N at $s-(1+\alpha)/R_0$, clearing denominators by
$R_0^4,R_0^3$ respectively. Use the ordering and differences in
68. In descending powers of $\omega^2$ the four coefficients
of the real part of the product of the shifted N at $s=i\omega$
and shifted M at $s=-i\omega$ have respectively
77244, 200160, 175658, 98210 positive terms for $u\ge z$, and
77244, 184122, 168206, 96662 for $z\ge u$. No negative terms
occur. Each has a surviving term at zero differences and $e=0$.
This excludes roots in the entire strip, using stability at zero
shift. Strictness allows a slightly larger shift by continuity
for fixed parameters.

Henceforth scale to $l=1$, and set $k_0=1/q$, $\eta=\beta h$,
$L=1+ak_0/(2(a+1))$. By the weight argument of 68 we may take
$\theta=1-L/\eta$ if $\eta\ge L$. The finishing condition is
\[
 k_0(\gamma-27/32)>\frac{11}{10}(3/4-2\gamma/3)+1/(27h),
 \qquad\gamma=\beta+(1-\beta)\theta h/E .                    \tag{1}
\]
For a nonnegative kernel as in 114 we may instead take $\theta=1$.

## Positivity for $q\le2/11$

Use the Markov construction of 114, now with a block of length 3.
Let $q_0=2/11$, $a_0=5/2$. For each time v in $[b,c]$ with
$b\ge2$, the unkilled transition density is at least
$d=1-4\exp(1-2b)$ and the density on the longer half of an
endpoint-conditioned path is bounded in the convolution estimate
by $U=1+4\exp(1-b)$. More precisely, splitting the integral of
the product of the two transition densities at $v/2$, the factor
with longer time is at most U. The other factor integrates on
its half to at most $1+c/2$ by (2) of 114. Jensen thus gives a
lower bound for every killed density
\[
             B=d\exp(-2q_0 U(1+c/2)/d).
\]
Use $B=0$ on the first interval starting at zero.

With initial nonnegative mass one, while $0\le x\le1$ the
variation of constants in 114 gives, for $S=\exp(-q_0(1+c))$,
\[
 x\ge S-cq_0/a_0,\qquad Z\ge B-(1-S)/a .
\]
The second estimate holds for **each** density. Indeed reverse
the killed chain with respect to the original stationary masses.
Killing at the first state is unchanged, and the forward density
from state one to m equals the reversed density from m to one.
Multiplying its integral by q gives the lost mass from m in the
reversed killed chain, at most $1-S$ by Jensen and the same
occupation estimate. This bounds the subtracted convolution since
$x\le1$.

The checker gives the following rounded-down lower bounds, using
the odd Taylor polynomial through degree 35 for lower bounds on
exponentials and reciprocation for upper bounds.

| interval | B | $2S-1-cq_0/a_0+a_0B$ |
|---|---:|---:|
| $[0,2]$ | 0 | .013 |
| $[2,5/2]$ | .064 | .036 |
| $[5/2,3]$ | .144 | .110 |
| $\{3\}$ | .230 | .324 |

Consequently $x>0$ and $x+aZ>0$, so $x'=-q(Z+x/a)<0$
continues the estimates. At time 3, $B>(1-S)/a_0$ and all
densities are positive. Repeat by homogeneity as in 114 to
obtain the claimed kernel sign.

## Joining the estimates

Use the derivative polynomial Q of 114 with $S=u^2+b_1^2+b_2^2$
in this paragraph. The lower bound there for $Q_1+2\sqrt{Q_0Q_2}$ is
\[
 -\beta S+(5/8-\beta)k_0+\eta(a-k_0)
 +2\sqrt{a(\eta+\beta(a+1))(S+k_0^2)} .
\]
At $\eta=0$ this is positive by Cauchy–Schwarz, since
$S\le1$, $a\ge5/2$ and $0<\beta<1$. It remains positive for
$k_0\le a$. When $a<k_0\le11/2$ use concavity in $\eta$
up to $25a/2$. At that endpoint the bound is at least
\[
 -1-3k_0/8+(25/2)a(a-k_0)+2\sqrt{25/2}\,a k_0.
\]
This increases in a for $a\ge5/2$ and is positive at $a=5/2$
by checking the two endpoints in $k_0\in[5/2,11/2]$.

For $k_0\ge11/2$ the same derivative argument works up to
$\eta=3a$ as in 114. Explicitly, at this endpoint use the
lower bound $-1-3k_0/8+3a^2+(2\sqrt3-3)ak_0>0$.
Above it the positive kernel gives
$1-\gamma\le(a+1)/(4\eta)<7/60$. With $h>15/2$ this gives
(1) directly.

It remains to take $a<k_0\le11/2$ and $\eta>25a/2$.
Here $\eta>L$ and the larger shift gives
\[
 1-\gamma=(1-\beta)\frac{\beta(a+1)+L}{\beta(a+1)+\eta}
 \le\frac{(a+1)/4+L}{25a/2}
 \le\frac{7/8+1+5k_0/14}{125/4}.
\]
Indeed the middle bound decreases with a. Insert this lower
bound on $\gamma$ and $h\ge125/4$ into the margin in (1).
The resulting concave quadratic in $k_0$ has values
$689/60480$ and $1079/1512000$ at $5/2$ and $11/2$.
Thus (1) holds throughout. All cases are covered.

# A nonlinear bound across the two-stage transfer region

Use the [remaining large-sensor limit](72_transfer_limits.md)
and its [frequency notation](73_return_phase.md). As there, scale
amounts by k so that $k=1$. Write
\[
 s_0=A\alpha/\beta,\qquad \alpha=CF/(B(D+F)),\qquad
 \beta=O/(N+O),\qquad \rho=R/s_0,\quad c_0=A\alpha/O.
\]
In original units $\rho=kR/s_0$. A necessary condition on every
remaining limit of failures is
\[
 \boxed{\displaystyle
 (g+c_0)(\rho-1/g)\left(\beta+\frac{1+\alpha}{g}-\frac78\right)
                      \ge\frac{441}{512}.}                     \tag{1}
\]
Here $g=1+\lim(mkE)/f$ uses original E and limiting flux f
in the scaled concentration unit. Necessarily $g\ge1$ and
$\rho>1/g$ in this positive case. This test has no restriction
on the return time l or on the relative speeds of the two stages.

For instance in time units with $A=B=C=D=F=O=1$, take N in
any compact positive range with $N\ge1/2$. For $kR\le9s_0/8$,
all sufficiently large $kE$ give global convergence uniformly in
$b,I,J,m$, including zero growth with the usual boundary exception.
Indeed the left side of (1) is largest at $\beta=2/3$ and
$\rho=9/8$ whenever the last factor is positive. Subtracting
that bound from the right and multiplying by $g^2$ gives
\[
 15g^3/64-1409g^2/1536+53g/96+3/4>0\quad(g\ge1)
\]
by the [exact root check](computations/verify_return_sector.py).
The conclusion follows by the sequence argument of 72.

At zero growth $g=1$. For arbitrary fixed values of the seven
rates this proves convergence at sufficiently large $kE$ for
$\rho$ up to any fixed bound strictly below
\[
              1+\frac{441}{512(1+c_0)(\beta+\alpha+1/8)} .
\]
The threshold on $kE$ is uniform in $\rho$ in this range and
in the three transfer rates.

## Nonlinear amplitude bound

On a hypothetical compact invariant limit set away from equilibria,
let $H_m$ be the maximum of the dephosphorylation complex ratio H.
Write $H_0$ for its minimum. Equation (7) of 72 gives
\[
 U=1-1/g+L_1 S+(h_b/\bar a)(K H-H),\qquad K=1-\bar a s D_1 .
\]
Indeed $D_1$ is a positive sum of first-order resolvents of
total residue $1/\bar a$ by its behaviour at infinity. Thus K
is a positive probability convolution. The transfer $1/P$ from
H to S is also a probability convolution. The transfer from H
to $w/f$ has gain l and nonnegative kernel, by the original
two-compartment equations for r,c with nonnegative off-diagonal
entries and stable linear part.

We have $H_m\ge1$. Otherwise at a minimum of H one has
$U\ge1-1/g+H_0/g\ge H_0$ and $Y=H_0/U\le1$, since $H'=0$.
But $w/f\le l H_m$ and $h/f\le h_b H_m$ force $Y>1$.
At a maximum of H,
\[
 U\le1-1/g+H_m/g\le H_m,\qquad Y=H_m/U\ge1 .
\]
Thus the amount of free output there is at least $y_0=s_0/g$.
This improves the trivial bound $f h_b H_m\le R$ to
$f h_b H_m\le R-y_0$. Globally
\[
 U\le1-1/g+(1/g+h_b/\bar a)H_m
 \le(1+c_0/g)H_m .
\]
Since $y_b=y_0/f$, we obtain the sector bound
\[
         0<h_b U/y_b\le(g+c_0)(\rho-1/g)=:B .                 \tag{2}
\]

## Uniform frequency margin

Use $X=V-U=-UQ/y_b$ and $Q=y_b(1-Y)$ as in 73.
In its frequency notation,
\[
 \Re(X_0\overline{Q_0})
 \ge-h_b(\beta+(1+\alpha)/g-7/8)M,\qquad
                   |X_0|^2\ge(441/512)M .                    \tag{3}
\]
The first is the real part bound of 73. For the second recall
$P=1-K+\mathrm i u$, $K\le u^2/4$ and $M=u^2-K+K^2$.
Here K denotes the scalar in 73, unrelated to the convolution
above. When $K\le1$, $\Im X_0\ge u$ and $M\le u^2$.
When $K>1$,
\[
 \Re(X_0\bar P)\ge |P|^2-(K-1)/8,\qquad
       M=|P|^2+K-1,\qquad 0\le (K-1)/|P|^2\le1/8 .
\]
Indeed $\Re L_1\ge-1/8,\ \Im L_1\le0$, and
$|P|^2\ge(K+1)^2$. Cauchy–Schwarz now gives the claimed
constant $(1-1/64)^2/(1+1/8)$.

If (1) fails, choose a number $C<1/B$ with
$C>0$ and $(441/512)C>\beta+(1+\alpha)/g-7/8$.
By (3) the frequency pairing
$\Re(X_0\overline{Q_0})+Ch_b|X_0|^2$ is nonnegative, including
at zero. Consequently $[XQ]+Ch_b[X^2]\ge0$ under invariant
averaging by 73. Yet pointwise
\[
 XQ+Ch_b X^2=-\frac{UQ^2}{y_b}(1-Ch_b U/y_b)
             \le -(1-CB)\frac{UQ^2}{y_b} .
\]
As in 73 the resulting zero of Q on the support forces equilibrium.
This proves (1).

## The earlier sign reversal

One can use (2) with a direct polynomial test instead of the
uniform estimate (3). For $A=B=C=D=F=O=1$ and $g=1$, the
following sufficient bounds apply to the remaining limit at
arbitrary $N>0$. For $l\le15$ use 73 with no amplitude bound.

| Maximum l | Required strict upper bound on $B=3(\rho-1)/2$ |
|---:|---:|
| 16 | 100 |
| 17 | 40 |
| 18 | 20 |
| 22 | 10 |
| 30 | 5 |

For each row with bound b, the [checker](computations/verify_return_sector.py)
proves $\Re(X_0\overline{Q_0})+|X_0|^2/b\ge0$ on the interval
from 15 to the stated maximum. With the cleared numerators of
73 the polynomial is b times $1+N$ times its original real part,
plus the squared modulus of the cleared X numerator. The same
parameter substitution with power four gives 45 nonzero coefficient
polynomials per row, ten requiring exact root counts. The strict
bound on B gives the same contradiction by taking $C=1/b$.

In particular at $N=1/1000,\ l=16,\ \tau=399/100$ the negative
static sign in 73 is harmless for $\rho<1+200/3$. One may take
$f=1$ and $R=17+1001/2000$ in scaled units, giving
$B=51000/1001<100$. This is a conclusion for finite sufficiently
large sensor abundance along sequences with those limiting data.
It does not rule out all larger values of $\rho$.

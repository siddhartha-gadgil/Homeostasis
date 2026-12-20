# All growth and dissociation rates at large sensor excess

**Theorem.** Take $A=B=C=D=F=O=1$ in the notation of
[04](04_execution_trace.md), and let N range in any compact
positive interval. For all sufficiently large $E/R$, global
convergence holds for every $b,k,I,J>0$ and $m\ge0$.
Use the closed boundary convention of 04.

This removes the last growth and dissociation condition in
[104](104_return_motion.md). In particular no minimum proportion
of exits from the OmpR-P complex by dissociation rather than
catalysis has to be specified in advance. The threshold can
depend on the chosen interval for N. The result tests sensor
overexpression in the model, with no claim that cells normally
have excess EnvZ.

## Reduction and scope of the exact tests

Use the two-stage limit and notation of 104. Its long-return
argument works down to $l=24$. In (2) of 104 take $p=1/5$
through $\mu=7/10$, since $1-x-(7/10)x d(x)>0$ at $x=.16$.
The same estimate of the contributing mass applies. With the new
split, both gaps after (3) remain positive at $l=24$ by the
[exact checker](computations/verify_all_returns.py), hence for
larger l by monotonicity.

For $l\le24$ write $a=1/l,\ b=1/\tau$ locally. Thus
$a\ge1/24,\ b\ge4a$. By [76](76_cubic.md) we can skip
$12\le l\le24,\ b\le1/2$. In particular it suffices to treat
$b\ge1/3$, with $b\ge1/2$ if $a<1/12$.
We extend the cubic dissipation test of 76 to this entire domain.

Use its polynomials
\[
 \begin{aligned}
 B&=(s+1)(s+b)+ab,\quad D=\Delta B/4,\qquad
 n=(2abT-s(B-s-b)Z)/4,\\
 k&=D-s(n+D/2),\qquad G=n/D .
 \end{aligned}
\]
Here $T,Z,\Delta$ are those of 104, G includes the positive
scaling g of 76, and k denotes a polynomial only.
The inverse Laplace transform K of $k/D$ is the kernel in
the cubic test. It suffices for some $c,d>0$ to have
\[
 K(t)+ce^{-dt}\ge0,\qquad
 \Re(sG)\ge c\omega^2/(d(d^2+\omega^2)),\qquad s=i\omega.     \tag{1}
\]
Indeed this bounds the negative part of K as in 76.
The second inequality is checked for each indicated c,d on
the whole wedge $a\ge a_0,\ b\ge4a$ by substituting
$a=a_0+u,\ b=4a+v$ and clearing positive denominators.
Each nonzero coefficient in u,v of the resulting real part
after division by $\omega^2$ is positive at zero and has no
positive root in $\omega^2$. The polynomial checked is
\[
 \Re\big[(sn(d^2-s^2)d+cs^2D)\overline D\big]/\omega^2 .
\]

## Checking positive kernels

Start with $R=k(s+d)+cD$ over the monic denominator $A=D(s+d)$.
If z is the coefficient of degree five in R then for $h>0$
\[
 \frac R A=\frac z{s+h}+\frac1{s+h}\frac{(s+h)R-zA}A .
\]
Apply this recursively as in 76, checking $z\ge0$ each time.
For the final numerator use successive division by linear factors,
checking that each constant remainder and the last coefficient
are nonnegative. This writes it as a nonnegative combination
of prefix products. The recursion and division use exact polynomial
arithmetic after mapping parameter intervals $[u,v]$ to
$(u+v t)/(1+t)$, clearing positive denominators and checking
coefficient signs. Endpoints follow by continuity. The checker
specifies all subdivisions, shifts, iteration counts and factor
orders. The choice of order only affects the success of the
coefficient checks.

For real poles use factors $s+p$ where p bounds the corresponding
pole rate from above. The quotient $(s+p)/(s+q)$ for $p\ge q>0$
has a positive impulse measure. The three rates of $\Delta$
are bounded above by $.198063,1.556,3.25$ respectively, also
allowing $.199$ for the first. In each prefix, unpaired real
denominator factors simply give further positive convolutions.

### A pair which may become complex

Write $r=(1+b)/2$ and $B=(s+r)^2+w^2$ with
$w^2=ab-(b-1)^2/4\le r-3/4$. In the checks called
"box" and "complex" we reserve the denominator $s+d$ with
$d=1/4$ and use two copies of $s+r$ as the factors for B.
We must show the three kernels
\[
              \frac{(s+r)^i}{(s+d)B},\qquad i=0,1,2
\]
are nonnegative. If $w^2\le0$ this follows by positive real
poles for $i=0$, the half sum of the two resolvents for $i=1$,
and $(s+r)^2/B=1+|w^2|/B$ for $i=2$.

Otherwise take $w>0$, $q=r-d$. Then $q\ge w$ by the displayed
bound on $w^2$. After removing the factor $e^{-dt}$ the first
kernel is
\[
 I(t)=\int_0^t e^{-qv}\sin(wv)/w\,dv .
\]
It is nonnegative by pairing adjacent half periods, and is at
most $1/q^2$ by $\sin(wv)\le wv$. The third is $1-w^2 I(t)\ge0$.
The middle kernel after the same scaling is
\[
 \frac{q+e^{-qt}(w\sin wt-q\cos wt)}{q^2+w^2}.
\]
Its derivative is $e^{-qt}\cos wt$, so the first local minimum
occurs at $3\pi/(2w)$ and is positive since $q\ge w$.
Subsequent minima are larger. Thus all prefix products used
here give nonnegative kernels.

### Coverage of parameter space

* For $1/3\le b\le1$ use the small b boxes, with the
  earlier omission from 76. For $1\le b\le2$ these boxes
  are needed only when $w^2\ge0$. In that case
  $b\le1+2a+2\sqrt{a(1+a)}$, giving the upper cutoffs in
  the checker. For $2\le b\le27$ and $w^2\ge0$ use the
  complex boxes, substituting
  $ab=(b-1)^2/4+z(2b-1)/4$ with $0\le z\le1$.
  The minimum a on each such box occurs at the lower endpoint
  of b and $z=0$. All these tests take $d=1/4$.
* For $b\ge1$ and real rates $x\le y$ of B we have $x,y>1$,
  $b=x+y-1$, $ab=(x-1)(y-1)$. For $y\le11$ put
  $t=x-1,\ u=y-1$. Since $24tu\ge1+t+u$,
  $u\ge1/4$ and $(1+u)/(24u-1)\le t\le u$.
  The checker uses the lower bound at the upper endpoint of
  each u interval. For $t<1$ take $c=.0048$, otherwise
  $c=.018$ since $a\ge1/3$. Use $d=.25$. The covering boxes
  can include extra points with $a<1/24$. For this reason
  the first remainder at $s=-.198063$ is proved separately
  on the true domain. The initial R there is positive by
  coefficients in $a-1/24,b-1$. A there is negative and
  each recursion preserves the sign of R at this point.
* For real rates with $y\ge11$ use $c=.0015,\ d=.17$.
  First cancel $s+y$ by writing
  $R/A=((2+c)+(R-(2+c)A_1)/A_1)/(s+y)$,
  where $A_1=A/(s+y)$. For $x\le11$ use $x\ge25/24$
  and $y=11+v$ with $v\ge0$. For $x\ge11$ substitute
  $x=11+u,\ y=x+v$ with $u,v\ge0$ and go straight to
  the prefix test.

### The unbounded complex case

It remains to handle $r\ge14,\ w>0$. Here $a\ge(r-1)^2/(2r-1)
\ge25/4$. In this region K itself is positive. Write
$\delta=\Delta/4$. Direct polynomial expansion gives
\[
 \frac{k}{D}=\frac{4s^2+11s+2}{2\delta}
       +\frac{ab}{B}\frac{s(s^2+2s-2)}{2\delta}.
\]
At the poles $-\lambda_i$ of $\delta$ in increasing order of
rate, the residues of the two fractions with denominator
$2\delta$ lie in the following intervals, multiplied by $10^{-4}$:
\[
 (-27,-26),\ (11831,11832),\ (8194,8195);\qquad
 (564,565),\ (-9117,-9116),\ (-6448,-6447).
\]
These follow by the rational isolations in the checker. The
multiplier $ab/B(-\lambda_i)$ is between $25/29$ and one for
the first pole. For the other two it is between one and
$1/(1-(\lambda_i-1)/a)$. The actual residues $R_i$ thus satisfy
\[
 .045<R_1<.054,\qquad .18<R_2<.273,\qquad -.19<R_3<.175 .
\]
Consequently their combined kernel is at least
$.035 e^{-\lambda_1 t}$.

The remaining kernel is
$e^{-rt}(C_1\cos wt+C_2\sin(wt)/w)$. The leading coefficients
at infinity give
\[
 C_1=2-\sum R_i,\qquad
 C_2=ab/2-9/2+r C_1+\sum\lambda_i R_i .
\]
In particular $0<C_1<2$ and $0<C_2<r^2$, using
$(r-1)^2\le ab\le(r-1/2)^2$.
The cosine can be negative only after $t>1.5/\sqrt r$,
the sine only after $t>3/\sqrt r$. After dividing by
$e^{-\lambda_1t}$ their total negative contribution is at most
\[
 2e^{-1.5(r-.2)/\sqrt r}
 +3r^{3/2}e^{-3(r-.2)/\sqrt r}<.035 .
\]
Indeed $t e^{-(r-.2)t}$ decreases in the latter range, both
bounds decrease for $r\ge14$, and at 14 use $e^5>140$.
This proves positivity. The checker also verifies the frequency
bound with $c=.01,\ d=.25$ here.

The tests cover all remaining parameters of the two-stage
return, proving the theorem by 72 and 74. The certificate
uses SymPy and python-flint with assertions enabled. It checks
polynomial inequalities and kernel decompositions. The reduction
to invariant measures and the convolution argument are analytical.

## Stability of the hypothesis under perturbations

**Corollary.** Fix any compact positive range for $N/F$. There are
$\epsilon>0$ and $K<\infty$ such that the same conclusion holds if
$E/R\ge K$ and each of $A/F,B/F,C/F,D/F,O/F$ differs from one by at
most $\epsilon$. There is still no restriction on the transfer
parameters, output association or dilution.

Indeed take failures with $\epsilon=1/n$ and $K=n$, and change time
units to make $F=1$. All seven rates required by 74 and 72 stay in
compact positive ranges. The limiting two-stage system then has
exactly the six equal rates excluded above. This compactness argument
does not estimate the size of the neighbourhood.

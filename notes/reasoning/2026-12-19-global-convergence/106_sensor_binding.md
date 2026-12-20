# A sensor-only sufficient bound independent of regulator abundance

**Theorem.** In [04](04_execution_trace.md) use time units with
$F=1$. Keep A and N in compact positive ranges. There are
$\epsilon>0$ and $K<\infty$ such that, for $B,C,D,O$ within
$\epsilon$ of one,
\[
                          k\min(E,R)\ge K
\]
implies global convergence for all $b,I,J>0$ and all dilution
rates $m\ge0$, with the usual closed exception.

**Corollary.** If A also lies sufficiently close to one, the
hypothesis can be replaced by $kE\ge K'$ for a possibly larger
constant, with **no condition on R**. In unscaled units use $kE/F$.
Indeed [105](105_all_returns.md) applies for $E/R\ge L$ for
some fixed $L\ge1$. Otherwise $\min(E,R)\ge E/L$. Take the
smaller neighbourhood and $K'=KL$.

The corollary allows arbitrary transfer kinetics, even when the
regulator supply is insufficient to keep the sensor saturated.
The large product can result from high sensor abundance or rapid
association of free OmpR-P with ADP-bound EnvZ. The conclusion
is about convergence. It gives no lower bound on free OmpR-P.

## Limiting problem

Assume failures with $B,C,D,O\to1$ and $k\min(E,R)\to\infty$.
The reduction of [84](84_output_only.md) and
[86](86_output_growth.md) applies as follows. Use [40](40_diameter.md)
to take $0\le m\le1$ in the limit and [74](74_output_graph.md)
to exclude diverging $E/R$. Normalize $E=1$ (we keep E in the
calculations). By [78](78_uniform_transfer.md) the two rates
$J,d=bRJ/(I+J+m)$ are bounded below. If both diverge use
[81](81_switch_barrier.md) for bounded R, since its rate tests
are strict at the limit, and [80](80_rapid_growth.md) for
diverging R. Thus the finite d or the diverging d with finite J
compactness proof of 84 applies, including the positive growth
modifications in 86. The equilibrium lower bound for a in 86
uses a strictly positive limiting bracket
$1-m/((2+m)(1+m))$ for $m>0$. For $m=0$ use 84 directly
for equilibrium bounds. These reductions do not need the
exponential comparison condition of [85](85_release.md).

It suffices to show that the free output y vanishes on the
absolute limiting trajectories. The normalized zero-output
arguments of 84 and 86 then give the contradiction via
[44](44_fast_limits.md) or [83](83_correlation.md).
Use the translate closure of 86, and let Y be its maximum y.
Set $j=Jc$ as in that proof, retaining j as a variable in the
limit. Here $ay=0$ and
\[
 \begin{aligned}
 z'&=Aa+t+j-(2+m)z+mE,\qquad t'=z-(2+m)t,\\
 (y+h)'&=j-h-m(y+h),\qquad
 h'=\begin{cases}z-mh&y>0,\\ j-(1+m)h&y=0\end{cases}
 \end{aligned}
\]
almost everywhere. The supply terms in the transfer comparison
are $t-m(p+c)$ and $h+m(y+h)$.

## Averaging the two nucleotide rows

The comparison variable in 86 uses z. Retaining half the
combined amount of z and t reduces its loss rate. A correction
for synthesis preserves the inequality at maximum output.
Write
\[
 n=z+t,\quad e=\frac{mE}{2(3+m)},\qquad
 Q=h+n/2+e+mY,\qquad g=j-Q .
\]
Then $n'=Aa+j-(1+m)n+mE$ and
$(z-t)'=Aa+j-(3+m)(z-t)+mE$.
Integration from the past gives
\[
 n\ge mE/(1+m),\qquad z\ge n/2+e,\qquad t\le n/2 .
\]
Also $x=y+h-Y-n$ satisfies
$x'=-(1+m)x+y-(1+m)Y-Aa-mE$, so
\[
 x\le-mE/(1+m),\qquad
 m(h+y-Y)\le mn-m^2E/(1+m)\le n/2 .
\]
For the last inequality use $n\le E$ and $m\le1$.
Thus both supply terms are at most Q. At maximum output,
$Q\le h+z+mY$.

For $g\le0$ use $h'\ge j-(1+m)h-mY$ to obtain
\[
 Q'\ge\tfrac32 j-Q+e-mh/2\ge\tfrac32 j-\tfrac98 Q .          \tag{1}
\]
Here are details of the second inequality. We need
$9e+n/2+(1-4m)h+mY\ge0$. By the bound on x the left side
is at least
\[
 9e+(1/2-m)n+(1-3m)h+m^2 E/(1+m).
\]
For $m\le1/3$ this is immediate. Otherwise use
$h\le E/(1+m)$. When $m\le1/2$ substitute
$n\ge mE/(1+m)$, and when $m>1/2$ substitute $n\le E-h$
first and then $h\le E/(1+m)$. Both give the lower bound
\[
 9e+(1-5m/2)E/(1+m)
      = E\,\frac{3-2m+2m^2}{(1+m)(3+m)}>0 .
\]

For $g\ge0$ use $h'\ge n/2+e-mh$ to obtain
\[
 Q'\ge g/2+n/4+(1-m)h/2+mY/2+3e/2 .                          \tag{2}
\]

## Contact and the output maximum

For diverging d with finite J, or finite d with $\tau=0$
where $\tau=\lim 1/(I+J+m)$, both input bounds give
$j'\le0$ when $g\ge0$ and $j'\le C(-g)$ when $g\le0$
for a fixed finite constant C, as in 86. Thus (2) gives
$g\le0$ by boundedness in the past. For positive m there
is no zero of g since (1) gives strictly positive $Q'$ near
a contact while $j'$ has upper bound tending to zero.

For finite d with $\tau>0$ the variable $v=j+j'/J$ of 86
is nonincreasing wherever $v>\max(Q,j)$. If g takes a positive
value, translate to a positive maximum. There $j'>0$ by (2)
and the left difference quotient. For positive m the same
conclusion holds at a maximum equal to zero by (1).
Consequently $v>j\ge Q$. The preceding interval on which
$v>\max(Q,j)$ has finite length since $v-j$ is bounded
below by its positive terminal value and $j'=J(v-j)$.
It begins at $v=Q>j$. But (1) is exactly the exponential
comparison of 85 with loss $9/8$ and forcing $3/2$.
This excludes contact with Q, a contradiction.

Thus $g<0$ for positive m. If $Y>0$, at its maximum we have
$y'=j-h-z-mY\le g<0$ by the continuous equation near the
maximum, impossible. For zero m we have $g\le0$, giving
$y'\le0$ wherever y is positive. A positive value would
give a backward limit with constant positive y. On that limit
$a=0$ and $h'=z$, $j=h+z\le h+n/2$, so $z=t$ identically.
The difference equation forces $j=0$, hence $z=t=h=0$.
This contradicts the shifted weight bound of 84 in the
infinite output-association limit. This proves the theorem.

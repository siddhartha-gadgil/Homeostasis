# Large EnvZ excess with arbitrary transfer kinetics in the six equal rate family

**Theorem.** Set $A=B=C=D=F=O=1$ in [04](04_execution_trace.md).
Keep N in a compact positive range. For all sufficiently large
$E/R$ there is global convergence for **all** $b,k,I,J>0$
and $m\ge0$ provided
\[
                         m=0\quad\text{or}\quad N\ge1/2 .
\]
Use the closed boundary classification of 04. Here R denotes total
OmpR. The threshold on the abundance ratio does not depend on either
absolute abundance. The rates can also be in common time units
with the bound on N relative to their common value.

The limit of sensor excess still allows a finite delay in recycling
regulator through the phosphotransfer complex. The new argument
handles arbitrarily long mean return times without a restriction
on how that time is divided between the two stages. It uses the
sign of the free-output error and the total variation of a scalar
impulse response. It makes no small oscillation assumption.

## Remaining limit

By [74](74_output_graph.md) and [72](72_transfer_limits.md)
a sequence of failures with $E/R\to\infty$ forces the positive
two-stage return limit of 72 on a compact invariant set away from
equilibria. Use its invariant averages and notation (7).
In particular $h_b=1$, $0<\tau\le l/4$, $\mu=1/g\in(0,1]$,
$\beta=1/(1+N)$, $s$ denotes differentiation, and
\[
 T=2+s,\quad Z=2(1+s)(3+s),\quad
 \Delta=4(s^3+5s^2+6s+1),\quad D=Z/\Delta,\quad L=2T/\Delta .
\]
Here D and L denote transfers only. Write h and j for H and S
of 72 **minus one**. With $P=1+ls+l\tau s^2,\ W=l(1+\tau s)$,
\[
 h=Pj,\qquad Q=y_b(1-Y)=h+Wj,\qquad
 X=UY-U=(1+\beta s+\mu sD)h-\mu L j .
\]
The crucial relations are
\[
       sQ=(1+s)h-j,\qquad X=-UQ/y_b,\qquad U>0 .             \tag{1}
\]
If Q vanishes on the support, all amounts are constant by the
stable filter equations of 76. Throughout use $\|z\|=[|z|]$.
A stable convolution acts with bound the total variation of its
impulse measure by stationarity and the triangle inequality.

## Kernel estimates

Put $R_0=(1+\beta s+\mu sD)^{-1}$. Both $R_0$ and L are
probability convolutions. Indeed the pole rates of D lie in
$(0,.2),(1,2),(3,4)$ by signs, and the zeros interlace so all
residues are positive. The function $1+\beta s+\mu sD$ has
strictly positive derivative between its poles and crosses zero
once on each of the four intervals. Thus
$R_0=\sum_i r_i/(s+x_i)$ with $r_i,x_i>0$ and
$\sum r_i/x_i=1$. For L pair its zero at $-2$ with the middle
pole, giving a positive impulse measure by partial fractions.
Its slowest exponential stage has rate below one.

Let $M_0=R_0 L$ and
\[
       D_0=(1-M_0)/s,\qquad T_0=D_0-M_0 .
\]
The first kernel is the survival function of a waiting time with
density the impulse response of $M_0$. Its integral is
$-M_0'(0)=\beta+3\mu/2+11/2\le8$. The density is at most
the survival function since its last independent exponential
stage can be taken with rate below one. Indeed condition on
the preceding stages, using the exponential density bound on
each remaining interval. Hence $T_0$ has nonnegative kernel
of mass at most seven.

The response $Z_0=(1+s)R_0$ has an atom $1/\beta$ at zero
and its remaining signed kernel has integral $1-1/\beta$.
Its positive part has mass at most
\[
 p=\begin{cases}1/5&\mu\le1/2,\\1/4&\mu>1/2.\end{cases}       \tag{2}
\]
In fact only the smallest pole rate x can contribute positively,
since $1-\beta-\mu D(-1)=1-\beta\ge0$ puts the second
rate at least at one. With $d(x)=D(-x)$ and
$1-\beta x=\mu x d(x)$ the contributing mass is
\[
 \frac{1-x}{1+\mu x^2 d'(x)}
 \le\frac{1-x}{1+x(1-x)d'(x)/d(x)} .
\]
Here $x>.149$, and $x>.160$ for $\mu\le1/2$, by substitution
in the root equation. The [exact checker](computations/verify_return_motion.py)
verifies both bounds on the last fraction up to the first pole
by counting roots of the cleared polynomial through $.2$.
In particular the remaining kernel has absolute integral at
most $1/\beta-1+2p$.

## All return times $l\ge26$

Substitute $h=R_0 X+\mu M_0 j$ into (1):
\[
        sQ=Z_0 X-(1-\mu)j-\mu T_0 sj .
\]
Pair this with $\operatorname{sgn}Q$, taking zero at zero.
The left side averages to zero by smoothing the absolute value
and dominated convergence. The atom of $Z_0$ gives
$-\|X\|/\beta$ exactly by (1). Bounding the rest proves
\[
 (1-2p)\|X\|+(1-\mu)[j\operatorname{sgn}Q]\le7\mu\|sj\|.
\]
Pointwise $j\operatorname{sgn}Q\ge |j|-2|j-Q/l|$.
But $Q/l=j+\tau sj+h/l$, so
\[
 (1-2p)\|X\|+(1-\mu)\|j\|
 \le (7\mu+2\tau(1-\mu))\|sj\|+2(1-\mu)\|h\|/l.              \tag{3}
\]

Set $B_0=\|X\|+(1-\mu)\|j\|$. Since
\[
 l(1+\tau s)sj=R_0 X-(1-\mu)j-\mu D_0 sj ,
\]
the positive unit-mass exponential filter gives
$(l-8\mu)\|sj\|\le B_0$. Also
$\|h\|\le\|X\|+\mu\|j\|$. Thus (3) implies
\[
 \left(1-2p-\frac{2(1-\mu)}l\right)\|X\|
 +\left(1-\frac{2\mu}l\right)(1-\mu)\|j\|
 \le\frac{7\mu+l(1-\mu)/2}{l-8\mu} B_0 .
\]
Both coefficients on the left exceed the fraction on the right.
For the smaller first coefficient it suffices to take $l=26$
by monotonicity. The checker verifies the resulting two quadratic
inequalities on the respective half intervals in (2).
Hence $X=0$ on the support, excluding failure by (1).
This long-return argument allows arbitrary $N>0$ even at growth.

## Shorter return times

The test of [73](73_return_phase.md) covers $l\le15$ since
$N\ge(1-\mu)/2$ under the theorem's hypotheses. The cubic
test of [76](76_cubic.md) covers $15\le l\le26$ when
$\tau\ge2$. For the remaining rectangle it suffices as in 73
to prove at $s=i\omega$
\[
 \Re\left(\left((1+\beta s+\mu sD)P-\mu L\right)
                          \overline{(P+W)}\right)\ge0 .
\]
The expression decreases in $\beta$ since
$\Im(P\overline W)=\omega(l^2-l\tau+\omega^2 l^2\tau^2)$.
We have $\beta\le2/(3-\mu)\le(2+\mu)/3$.
After substituting the last upper bound the test is affine in
$\mu$. The same checker treats its endpoints on $0\le\tau\le2$
and $15\le l\le20,\ 20\le l\le24,\ 24\le l\le26$.
After clearing $|\Delta|^2$ it maps each interval $[a,b]$ by
$(a+bu)/(1+u)$ with an independent nonnegative parameter,
clearing the squared denominators. Each nonzero coefficient
in those parameters is positive for $\omega^2>0$ by exact
root counting, and nonnegative at zero. This completes the proof.

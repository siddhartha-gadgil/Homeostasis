# Uniform observability of invariant fluctuations from free output

Use physical time and the [original rate notation](04_execution_trace.md).
On compact positive ranges of all eleven rates and both totals, and
$0\le m\le m_{\max}$, there is a common finite K such that every
invariant probability measure on the prescribed nonnegative class satisfies
\[
             \sum_{u=a,z,t,p,r,c,y,h}\mathrm{Var}(u)
                      \le K\,\mathrm{Var}(y).                  \tag{1}
\]
This includes mixtures and does not require a lower bound on the
concentrations or a gap from the closed threshold. In particular, an
invariant probability measure supported on a single output level must
be a point mass at equilibrium. In the closed class above threshold
there can be two equilibria, but they have different outputs.

The key is a derivative estimate obtained by pairing a scalar linear
operator with the derivative of its input. This is a passivity argument
in the spirit of [Arcak and Sontag](https://arxiv.org/pdf/0705.3188).
The dissipation persists at zero frequency in the derivative estimate
even when the scalar operator itself annihilates constants.

## Reduction to a scalar operator

Write $[\,]$ for invariant averages, $\|\cdot\|$ for the corresponding
quadratic mean, $\delta u=u-[u]$, and $\partial$ for time derivative.
Let $s=m+\partial$, $K_h=N+O$, $K_t=D+F$, $L=k[y]$,
$e=k\delta(a\,\delta y)$ and
\[
                     G(s)=s+C-CD/(s+K_t).
\]
Letters in this proof are physical rates or concentrations. For example
C is the rate from z to t, while c is the transfer complex amount.
Each inverse $(s+K)^{-1}$ with $K>0$ is the stable convolution from the
past with kernel $\exp(-(m+K)t)$, $t\ge0$. Its norm is at most $1/K$.
On the compact support the flow is complete by invariance and uniqueness,
and the derivatives used below are bounded. These filters commute with
differentiation on the signals in use.

The centered balances for $h,a+h,t,y+h$ and $z$ give
\[
\begin{aligned}
 (s+K_h)\delta h &=L\delta a+e,&
 B\delta z&=(A+s)\delta a+s\delta h,\\
 (s+K_t)\delta t&=C\delta z,&
 J\delta c&=s\delta y+(O+s)\delta h,\\
 G(s)\delta z&=s(\delta y-\delta a)+O\delta h .
\end{aligned}
\]
In the last line substitute for $J\delta c$ and $B\delta z$ in
the z equation. It follows that
\[
 \mathcal P(s)\delta a
 =B s\delta y+\frac{BO-sG(s)}{s+K_h} e ,
\qquad
 \mathcal P(s)=G(s)\left(A+s+\frac{Ls}{s+K_h}\right)
                    +Bs-\frac{BOL}{s+K_h}.
\]

## Derivative estimate

For any real smooth signal u on the support,
\[
 [(\partial u)\mathcal P(s)u]\ \ge\ (A+B)\|\partial u\|^2.
\]
Indeed at $s=m+\mathrm i\omega$ for $\omega>0$, G has nonnegative
real part and imaginary part at least $\omega$. The factor multiplying
G has real part at least A and nonnegative imaginary part, since
$s/(s+K_h)=1-K_h/(s+K_h)$. The last fraction with its negative
sign has nonnegative imaginary part too. Thus
$\omega\,\operatorname{Im}\mathcal P(m+\mathrm i\omega)\ge
(A+B)\omega^2$ on the whole real line. To pass from this scalar
inequality to the average one can use the spectral theorem for
the unitary time shifts on the invariant measure. Equivalently,
apply ordinary Plancherel on a long interval with smooth cutoff
equal to one except on unit end intervals. Derivative errors have
bounded integrals on the end intervals and filter errors decay
exponentially into the interval. Divide by the length and average
over initial data. The rational operators reduce by division to
polynomials and integrable exponential kernels, allowing a polynomial
factor in the kernel for a repeated pole.

Put $b_y=\|\delta y\|+\|\partial y\|$. Pointwise bounds on a and
its derivative give $\|e\|+\|\partial e\|\le K b_y$. The right hand
side of the scalar equation has norm at most $K b_y$ because
$s/(s+K_h)$ is bounded and G has order one. Pairing with $\partial a$
now gives $\|\partial a\|\le K b_y$. Throughout, K can increase
from line to line, uniformly in the stated parameters.

## Recovering the low-frequency component

Write $u\simeq v$ if $\|u-v\|\le K b_y$. Define nonnegative gains
\[
 g_h=\frac L{m+K_h},\quad g_z=\frac{A+m+m g_h}{B},\quad
 g_t=\frac{C g_z}{m+K_t},\quad g_c=\frac{(O+m)g_h}{J}.
\]
Then $\delta u\simeq g_u\delta a$ for $u=h,z,t,c$.
Indeed replacing $(s+K_h)^{-1}\delta a$ by
$\delta a/(m+K_h)$ costs at most $K\|\partial a\|$ and
$\|\partial h\|\le K b_y$ by the first balance. Use the remaining
balances in order, with the same replacement for the t filter.
Consequently
\[
 \delta p\simeq-g_p\delta a,\qquad
 \delta r\simeq-g_r\delta a,\qquad
 g_p=1+g_z+g_t+g_c+g_h,\quad g_r=g_c+g_h.
\]
Multiply $\partial c=bpr-(I+J+m)c$ by $\delta a$ and average.
Since $pr-[p][r]=r\,\delta p+[p]\delta r$, we obtain
\[
 (I+J+m)g_c\|\delta a\|^2+
 b[(g_p r+g_r[p])(\delta a)^2]
 \le K b_y(\|\delta a\|+b_y).
\]
Here $|[\delta a\,\partial c]|=|[(\partial a)\delta c]|$
by integration by parts. The coefficient $g_c$ may tend to zero
as the output mean tends to zero. But $[c]+[h]\le K[y]$
by the uncentered h and $y+h$ balances, and
$\|r-[r]\|\le K([y]\|\delta a\|+b_y)$.
Thus if $[y]$ is sufficiently small, $[r]\ge I_R/2$ and
\[
 [r(\delta a)^2]\ge [r]\|\delta a\|^2-
      K([y]\|\delta a\|+b_y)\|\delta a\|
\]
by the pointwise bound on $\delta a$. Absorb the term with $[y]$
using $g_p\ge1$. When $[y]$ is bounded below, $g_c$ is bounded
below. Both cases give $\|\delta a\|\le K b_y$ and the other
estimates give $\sigma\le K b_y$ with $\sigma$ the square root of
the left side of (1).

Finally the polynomial field is uniformly Lipschitz on the bounded
classes. Its mean vanishes, so $\|\partial x\|\le K\sigma$ by
subtracting the field at $[x]$ and centering. Hence
$\|\partial^2 y\|\le K\sigma$ by the bounded Jacobian. Invariance
implies $\|\partial y\|^2=-[\delta y\,\partial^2y]\le K\|\delta y\|\sigma$.
Substitution and Young's inequality give (1).

## Consequence for convergence

If the scalar output has a limit along a trajectory in the question,
the omega set has constant output. An invariant probability measure
there exists by compactness and time averaging. By (1) it is supported
at an equilibrium. In the interior case that equilibrium is attracting
by the [local stability proof](../2026-12-19-growth-stability/05_final_manuscript.md),
so the trajectory converges. The other cases follow from the
[boundary proof](04_execution_trace.md). Thus it would suffice to
prove scalar output convergence. The estimate does not by itself
exclude a nonconstant output on a compact invariant set.

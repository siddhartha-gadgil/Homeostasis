# A local obstruction for every separable penalty with component minima

The two-state entropy obstruction in [29](29_entropy.md) concerns a fixed
shape for the eight penalties. Here even choosing eight arbitrary smooth
shapes cannot help in general, even on arbitrarily small neighbourhoods.
The obstruction allows flat minima, asymmetric costs and nonconvexity.
It arose from testing diagonal metrics for the normalized variational
problem in [36](36_transverse.md), motivated by the monotonicity of
temporal Fisher information in [Markov relaxation](https://arxiv.org/abs/1810.06832).

Use [closed flux scaling](15_four_stage.md) with equilibrium amounts
$(.01,1,1,10,100,100,1,1)$ and $(q,d,i,n)=(.01,.1,100,100)$.
Let X be the eight **ratio deviations** from equilibrium and let f
be their field on the fixed class. Suppose
\[
                 S(X)=\sum_j g_j(X_j),\qquad
                 g_j\in C^1,\quad g_j(t)\ge g_j(0)=0
\]
locally. If $\dot S\le0$ on a neighbourhood of equilibrium within the
class then every $g_j$ is identically zero on a neighbourhood of zero.
In particular no such S is a local Lyapunov function with an isolated
minimum. The conclusion persists under small parameter changes including
small positive growth. This is a statement about individual minima,
not about arbitrary decompositions allowing signed costs to cancel.

## A two-dimensional witness

Take the columns of
\[
 V=\begin{pmatrix}
2940&104081\\ 5&792\\2&419\\-75.14&-895.081\\
-10&921\\-24&14\\285&-98799\\3115&5299
\end{pmatrix}.
\]
The [exact calculation](computations/verify_ellipse.py) checks both
total constraints on the columns and gives
\[
          V_j\cdot (Df(0)V)_j>0\quad\text{for every row } j .
\]
It uses amount derivatives, which scale each row by a positive factor.
Thus every diagonal positive quadratic form has positive mean derivative
for the linearization on the ellipse obtained from a uniform circle.
Strictness and continuous variation of the tangent planes prove
persistence of this witness. For the general claim use a singular
average over the entire interior of the ellipse.

## Disk argument

Integrate $\dot S(Vu)$ on $|u|<e$ in two dimensions against
$|u|^{-5/2}\,du$. The weight has infinite mass but each summand is
absolutely integrable since $f(Vu)=O(|u|)$ and the derivatives are
bounded. Choose e sufficiently small for the local sign hypotheses.
For each j separately rotate the disk coordinates to $(t,w)$ with
$X_j=\lambda t$, $\lambda=|V_j|>0$. The corresponding component of f,
a quadratic polynomial, has the form
\[
                a t+b w+c t^2+d t w+k w^2,\qquad a>0
\]
by the row test. The odd terms in w integrate to zero. For
$0<|t|<e$, let
\[
 A(t)=\int_{-l}^{l}(t^2+w^2)^{-5/4}dw,\quad
 B(t)=\int_{-l}^{l}w^2(t^2+w^2)^{-5/4}dw,\quad l=\sqrt{e^2-t^2}.
\]
The remaining drift density is $D(t)=a t A+c t^2 A+k B$.
It is strictly decreasing on each side of zero for e small enough.
Indeed on $t>0$, scaling $w=t v$ gives
$t A=2t^{-1/2}\int_0^{l/t}(1+v^2)^{-5/4}dv$.
Thus $M=-(t A)'\ge A/2$, and $M\ge 2t^2 e^{-5/2}/l$
from differentiating the upper limit (its exact contribution
is $2 e^{-1/2}/l$). Hence
$|(t^2 A)'|\le 3 e M$. Differentiating B under the integral gives
$|B'|\le (5/2)t A+2tl e^{-5/2}\le 6 e M$
since $A\ge 2l e^{-5/2}$. Parity gives the same estimates on the
negative side. Take $e(3|c|+6|k|)<a$ for each row.

Finally integrate $g_j'(\lambda t)D(t)$ by parts separately on the
two intervals. At the outer endpoints D vanishes, and at zero
$D=O(|t|^{-1/2})$ while $g_j(\lambda t)=O(|t|)$. Each integral is
therefore the integral of $-g_j(\lambda t)D'(t)/\lambda$, nonnegative
and strictly positive unless the penalty vanishes throughout that
interval. Since their sum was nonpositive, the claim follows.

The ellipse is a test ensemble, not an invariant measure. Mixed
quadratic terms do permit local Lyapunov functions by the Hurwitz
theorem. The area problem is also different since growth of a sum
of squared lengths need not imply growth of the enclosed area.

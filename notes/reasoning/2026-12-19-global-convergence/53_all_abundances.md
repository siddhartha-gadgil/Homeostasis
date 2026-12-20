# Full kinetic convergence independent of both association rates and totals

The projection in [52](52_lag.md) also yields an all-abundance theorem.
Use the physical notation of [04](04_execution_trace.md). Allow any
positive common rate scale $\omega$. Define
\[
 d=\sum_{s\in(A,C,D,F,I,J,N,O)}|s/\omega-1|.
\]
Then **for every pair of positive totals and all positive b and k**
the full eight-species solution converges to the positive equilibrium
from every nonnegative start under any one of the following conditions.

| Maximum d | Maximum $B/\omega$ | Minimum $m/\omega$ |
|---|---|---|
| $1/25$ | 2 | $1/2$ |
| $1/10$ | 3 | $3/5$ |
| $1/10$ | 10 | $3/4$ |

The rates in d are the eight first-order constants other than the
transition from free EnvZ to ADP-bound EnvZ. For example at d zero
the last line permits that transition to be ten times as fast as
the other first-order reactions while the dilution is three quarters
as fast. It also permits arbitrarily slow binding of ADP. The
[earlier diameter bound](40_diameter.md) would require at least unit
dilution in these units, and [43](43_open_rates.md) does not allow
an unbounded ratio of the two association rates. There are no
large-pool hypotheses and no small-error approximations here.

## Proof

Scale time to set $\omega=1$. Work on the prescribed class with the
exact projected deviations of 52:
\[
  (a+f,z,t,p+e,r+e,c-e,y+f,h-f).
\]
These are deviations from equilibrium, not absolute amounts.
Write $x=a+h$, $v=a-y$ and $X=(x,c,z,t,v)^\top$.
The difference and product projection gives
\[
 p=-x-z-t-c,\quad r=-x+v-c,\quad h=x-a,\quad
 y=a-v,\qquad pr\le0,\quad a(a-v)\le0.
\]
The last two inequalities concern projected deviations, since each
positive product is held fixed during projection. In particular
$a=a(v)$ is a fixed smooth function with $a(0)=0$ and derivative
$\ell\in[0,1]$. Let $1-\lambda$ be the corresponding derivative of p
as a function of $p-r$.

Here we keep J arbitrary. The identities needed to differentiate X
are precisely
\[
\begin{aligned}
 x'&=Bz-A(a+f)-mx,\\
 v'&=x'-J(c-e)+O(h-f)+m(x-v),\\
 z'&=A(a+f)+Dt+J(c-e)-(B+C+m)z,\\
 t'&=Cz-(D+F+m)t,\\
 c'&=\lambda\{Ft-J(c-e)-m(p+c)\}\\
    &\qquad +(1-\lambda)\{O(h-f)-J(c-e)-m(r+c)\}.
\end{aligned}
\]
Indeed the derivative of projected c is the convex combination of
the derivatives of $p+c$ and $r+c$. The errors satisfy
\[
 e'=c'+(I+J+m)(c-e)-\sigma e,\quad
 f'=x'-\ell v'+(N+O+m)(h-f)-\tau f ,
\]
with $\sigma,\tau\ge0$ as in 52. In particular the signs are valid
up to the nonnegative boundary. No lower estimate on either coefficient
is used.

Choose $Q\succ0$ and positive $\alpha,\gamma_e,\gamma_f$.
The Lyapunov function is
\[
 \mathcal V=\frac12(X^\top QX+\gamma_e e^2+\gamma_f f^2)
                    +\alpha\int_0^v a(\xi)\,d\xi .
\]
The integral is nonnegative. The function is positive definite on the
class by the reconstruction formulas. Let D be its derivative with
the terms $-\gamma_e\sigma e^2$ and $-\gamma_f\tau f^2$ omitted.
Thus $D\ge\mathcal V'$. In the eight independent coordinates
$(x,c,z,t,v,a,e,f)$ it is a homogeneous quadratic for fixed slopes.

The [exact checker](computations/verify_lag_forms.py) uses four sets
of [integer coefficients](computations/lag_forms.json). Split the first
line of the table at $B=1$. On each of the four regions use a fixed
energy. At the lower endpoint of m check
\[
                    D-\mu pr-\nu a(a-v)<0
\]
off zero with nonnegative $\mu,\nu$, at the four slope vertices and
both interval endpoints of B. For the remaining eight rates take
the sixteen vertices obtained by changing just one of the eight rates
by plus or minus the stated radius. The expression with multipliers
interpolated from the slope vertices is separately affine in each slope,
and affine in the rates. These $4\cdot2\cdot16$ tests therefore suffice
throughout the region at the lower endpoint. To handle unbounded
dilution check four more slope vertices with just the dilution
coefficient, setting the other first-order rates to zero and m to one.
This certifies that each increment of dilution can only improve the
derivative estimate. The artificial zero rates here refer to coefficient
extraction with coordinates and slopes fixed.

All 528 strict quadratic tests and four positivity tests on Q pass by
rational elimination. Thus $\mathcal V'<0$ off equilibrium. Taking its
maximum on the compact omega set proves convergence by the standard
class reduction. In particular no claim about switching between
different projected binding graphs is needed.

## Reproduction

With assertions enabled and SymPy installed run

    python3 computations/verify_lag_forms.py

The numerical search for the integer matrices is not needed for
verification. The kinetic reduction is analytical.

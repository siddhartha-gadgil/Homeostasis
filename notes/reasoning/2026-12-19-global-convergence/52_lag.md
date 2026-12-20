# A finite-concentration energy and independent fast association

Use either rate region in [51](51_lift.md) in the same $J=1$ units.
The following gives a finite sufficient test for convergence of the
original eight-species system. It involves only rates, dilution and the
positive equilibrium. One consequence is global convergence uniformly
for
\[
                   \min(b,k)\min(E,R)\quad\text{sufficiently large}
\]
where $A,B,C,D,F,I,N,O$ range in compact positive sets inside the
specified region and m ranges over the entire indicated half-line.
There is no constraint on either $b/k$ or $E/R$. This includes making
the two association constants independently large at fixed totals.

## Projection and kinetics

On the prescribed class subtract the positive equilibrium. Capital E
and R are physical totals, and stars denote absolute equilibrium amounts.
We represent actual signed deviations in species order as
\[
                 a+f,\ z,\ t,\ p+e,\ r+e,\ c-e,\ y+f,\ h-f .
\]
Here the letters without the errors denote projected deviations. For
each pair of absolute free binding reactants replace the pair by the
unique positive pair with their actual difference and equilibrium
product. Thus e is the common error for p and r, f that for a and y.
The complexes are adjusted to preserve both totals. The projection
onto the first coordinate at difference D and product P is
$\phi_P(D)=(D+\sqrt{D^2+4P})/2$.
Write $1-\lambda,\ell$ for its derivatives for the first and second
pairs respectively. Both are in $[0,1]$. The graph conditions
$pr,ay\le0$ hold in these projected deviations.

Define $x,v,q,u,w$ from projected variables as in 51, so
$x=a+h,\ v=a-y,\ q=Ox-c,\ u=Aa,\ w=Oa$.
With $K_c=I+1+m$, $K_h=N+O+m$, write
\[
 \sigma=b(r_*+r+e+p_*+p),\qquad
 \tau=k(y_*+y+f+a_*+a).
\]
The differences of actual association fluxes from equilibrium are
exactly $\sigma e,\tau f$. Nonnegativity implies
\[
 \sigma\ge b\sqrt{p_*r_*}=\sqrt{bK_c c_*},\qquad
 \tau\ge k\sqrt{a_*y_*}=\sqrt{kK_h h_*}.
\]
Indeed the sum of one actual and the other projected free amount
dominates each projected amount, as in [45](45_two_pools.md).

Put
\[
 H=\lambda(Ft-c-mp)+(1-\lambda)(q-w-mr),\quad
 R_e=H+(I+1)c,\quad
 R_f=Bz-u-mx-\ell(q+Bz-u-w-mv)+K_h(x-a).
\]
Differentiating the projection gives
\[
\begin{aligned}
 e' &= R_e-(I+m+\sigma)e-(1-\lambda)O f,\\
 f' &= R_f-\ell e-\big((1-\ell)(A+O)+N+m+\tau\big) f .
\end{aligned}
\]
For example, the projected c derivative is the convex combination
of the derivatives of $p+c,r+c$ with weights $\lambda,1-\lambda$.
Hence $sc=H+e-(1-\lambda)O f$. Subtract the actual complex derivative
$\sigma e-K_c(c-e)$ to obtain the first line. The second uses
$h'=x'-\ell v'$.

## Finite test

Evaluate the energy $\mathcal E$ of 51 at projected variables, with
the primitive taken along the exact projection graph. Set
$Z=(q,c,z,t,v,u,w)$. The [strengthened checker](computations/verify_lift.py)
checks strict positivity after subtracting $1/500$ times the identity
from each symmetrized loss matrix. Thus the derivative estimate for
the projected field with the errors set to zero is
$-\delta |Z|^2$ or smaller with $\delta=1/1000$.
The correction to this derivative is exactly $G_e e+G_f f$ where
\[
 \begin{aligned}
 G_e &= -q+w_c c-w_z z+w_v v+O u,\\
 G_f &= O(1-\lambda-A)q-w_c(1-\lambda)Oc+w_z A z
                    -(A+O)(w_v v+O u).
 \end{aligned}
\]
The [symbolic check](computations/verify_projection.py) verifies
both lag equations and this correction directly.

For any $\gamma_e,\gamma_f>0$ let $L_i$ be the largest Euclidean
coefficient norm of the linear form $G_i+\gamma_i R_i$ in Z at the
four choices $\lambda,\ell\in\{0,1\}$. Substitute $a=u/A$,
$x=(q+c)/O,\ p=-x-z-t-c,\ r=-x+v-c$. Convexity bounds the norm by
$L_i$ for all intermediate slopes. Put $T=(\gamma_e O+\gamma_f)/2$.
A sufficient test is
\[
 \begin{aligned}
 \gamma_e(I+m+\sqrt{bK_c c_*})&>T+L_e^2/\delta,\\
 \gamma_f(N+m+\sqrt{kK_h h_*})&>T+L_f^2/\delta.
 \end{aligned}
\]
Indeed differentiate $\mathcal E+(\gamma_e e^2+\gamma_f f^2)/2$.
Use $2|ef|\le e^2+f^2$ and
$L_e |Z||e|\le\delta |Z|^2/4+L_e^2 e^2/\delta$, and likewise for f.
This gives a strictly negative derivative off equilibrium on the entire
nonnegative class. At the maximum on a compact omega set the derivative
must be zero. Since the totals on that set are the prescribed ones,
this proves convergence for every nonnegative start, including starts
with different totals.

## Uniform consequence

For the asserted large-product regime take both weights one. By
[40](40_diameter.md) we only need bounded dilution, so T and both
coefficient norms are uniformly bounded independently of b and k.
Write $L=\min(E,R)$. The steady equations give $z_*,t_*\gtrsim E$
uniformly since $m$ is bounded below away from zero. If $c_*/L\to0$
on a subsequence, $Jc_*=(O+m)h_*+my_*$ forces $h_*,y_*=o(L)$
and $r_*\sim R$. Then $p_*=K_c c_* /(b r_*)=o(L)$ since
$bL\to\infty$. This contradicts $Ft_*=(1+m)c_*+mp_*$.
Thus $c_*\gtrsim L$. If $h_*/L\to0$, then
$(A+m)a_*=Bz_*-mh_*$ implies $a_*\gtrsim E$ and
$y_*=K_h h_* /(k a_*)=o(L)$, again impossible. Consequently
both square roots in the test diverge. This proves uniformity.

The constants obtained by separating the mixed terms are conservative.
Keeping the full quadratic form in $(Z,e,f)$ and testing its loss
directly at the slope vertices can improve them.

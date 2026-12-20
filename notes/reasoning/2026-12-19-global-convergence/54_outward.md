# A projected instability at an actual globally convergent point

There are parameters where the exact projection in [52](52_lag.md)
cannot give a local Lyapunov function of the separated form used in
[53](53_all_abundances.md), even with arbitrary state-dependent
estimates on slopes. This obstruction concerns an actual interior
equilibrium. A [rational check](computations/verify_outward.py)
also proves global convergence for this example by retaining the
unprojected free ADP-bound sensor. The use of a bounded range of
one coefficient in that alternative proof is related to
[regional analysis of slope-restricted systems](https://eprints.whiterose.ac.uk/id/eprint/209075/).

## Positive result without projection

Set the nine first-order constants equal to one. At a positive
equilibrium suppose
\[
 9/10\le b r_*\le11/10,\qquad
 1/200\le k a_*\le1/2,\qquad kR\le1/4 .
\]
Then every nonnegative start converges to this equilibrium at positive
dilution. These conditions exclude a positive closed equilibrium since
that would have $ky_*=1$.

Use actual concentration deviations throughout this paragraph, and put
$x=a+h,\ v=a-y$. In order $(x,c,z,t,v,a)$ the error dynamics on the
target class have the common loss $-m$ on every coordinate and
remaining field
\[
 (z-a,\ Gp+Lr-2c,\ a+t+c-2z,\ z-2t,\
    z-a-c+h,\ z-a-Ua-K(a-v)+2h),
\]
where $p=-x-z-t-c,\ r=-x+v-c,\ h=x-a$.
Here $G=br_*,K=ka_*$, while $L,U$ are b and k times the actual
absolute p and y concentrations respectively. This follows from
the exact secant expansion of the two binding fluxes.
The checker gives a positive definite Q with strictly negative
quadratic derivative at $L=0$ and all eight vertices for $(G,K,U)$
in the displayed ranges and $0\le U\le1/4$. Increasing L adds
$-2Q_{22}L r^2$ to the derivative because $Qe_2$ is $-Q_{22}$
times the coefficient vector of r. Thus strictness holds everywhere
on the target class. As usual, apply this at a maximum on the omega set.

## The example

Set $m=1/100$, $a_*=p_*=1$, $r_*=m$, $h_*=1/10$. Determine
\[
 z_*=1+m+mh_*,\quad t_*=z_* /(2+m),\quad
 c_*=(t_*-m)/(1+m),\quad y_*=(c_*-(1+m)h_*)/m,
\]
and set
\[
 b=(2+m)c_* /(p_*r_*),\qquad k=(2+m)h_* /(a_*y_*).
\]
Take the two totals from these concentrations. The equations for
$a+h,t,p+c,y+h,c,h$ hold by construction, so the total balances
give the remaining equations. The checker verifies positivity and
the preceding sufficient conditions strictly.

## A local obstruction, including the true graph slopes

Return to projected deviations. Work on the six-dimensional class in
smooth coordinates $(U,e,f)$, where now
$U=(v,w,t,g)$, $v=a-y,\ w=p-r,\ g=y+h$ and e and f are the common
binding errors of 52. These are local coordinates since the graph
projections are smooth, the totals give $z=-v-w-t$, and the complexes
and actual free concentrations are then recovered by 52. In the slice
$e=f=0$ the U field is exactly the static graph field of
[49](49_frozen.md). The slice need not be invariant.

Its U derivative at zero is $N(l,r)-m\,\mathrm{Id}$ with slopes
\[
                  l=a_* /(a_*+y_*),\qquad r=r_* /(p_*+r_*).
\]
The characteristic polynomial of N has values
\[
 -2572183141/21984007743,\qquad 7646303985/4342520048
\]
at $1/3,1/2$ respectively. Thus the U derivative has a strictly
positive real eigenvalue $\gamma$ with real eigenvector u. This is
a partial derivative of the projected components with respect to
the retained variables. It is not an eigenvalue claim for the
six-dimensional Jacobian.

Consider any twice continuously differentiable candidate with zero
gradient at the origin, positive definite Hessian P in the U variables
there, and zero mixed Hessian between U and the two errors. At actual
states $(\epsilon u,0,0)$ the U gradient is
$\epsilon Pu+o(\epsilon)$ and the lag gradient is $o(\epsilon)$.
The U velocity is $\epsilon\gamma u+o(\epsilon)$ and the lag velocity
is $O(\epsilon)$. Thus the derivative of the candidate is
\[
             \epsilon^2\gamma u^\top P u+o(\epsilon^2)>0
\]
for all sufficiently small nonzero $\epsilon$. These states are
physically admissible by interiority. In particular the energies of
52 and 53 are excluded at this point: their slow Hessian is positive
definite since the slow coordinates determine U with injective
linearization, and the primitive adds a nonnegative quadratic term.
All strict sign tests persist for small changes of the equilibrium
parameters with the same first-order rates.

The calculation explains why a certificate for all parameters will
need to retain some interaction with the binding errors, or use
different coordinates or a different class of Lyapunov functions.
The direct quadratic above has no requirement of separation after
the nonlinear change of coordinates.

# Global convergence for every regulator total at unit rates and enzyme total one

Set all eleven rates and E to one. Allow **every** regulator total $R>0$
and every dilution $m\ge0$. At positive dilution every nonnegative start
converges to the positive equilibrium. At zero dilution use the prescribed
totals as initial totals. For $R\le1$ every start converges to the boundary
equilibrium. For $R>1$ every start except the stationary boundary point
converges to the positive equilibrium.

This extends the [earlier proof](04_execution_trace.md) for $R\le1$.
Use its reduction to complete omega trajectories and its notation throughout.
Suppose $R>1$, put $d=R-1$ and exclude the stationary boundary start
at zero dilution. All the omega trajectories are interior.

## Bounds from the past

With $V=W-d$ and $L=3a/2+z+t/2+h$ the drift becomes
\[
 V'=(a/2)(L-V)+m(2-V),\qquad y=1+L-V .
\]
At its minimum on the omega set V is positive. Thus $y\le5/2$ and
$y+c+h\le3$ by the enzyme total, so $r\ge R-3$.

For $1<R\le4$ and $0\le m\le1$ we further have
\[
 y\le 1+19d/20.
\]
Indeed write $u=R-y=r+c+h$. Choose a complete trajectory through a
minimum $u_0$ at time zero. If $u_0\ge d/20$ we are done. Otherwise
$y(0)>1$ and $u'=ay-c-h+my$ gives $a(0)\le u_0$.
Since $u'\ge ay-u$, we have $u(t)\le u_0 e^{-t}$ for $t\le0$.
Write $[f]=\int_{-\infty}^0 e^{3t/2}f(t)\,dt$. Thus $[u]\le2u_0$
and $[ay]\le u_0-[u]/2$. Since $a\le ay+u$ we get $[a]\le2u_0$.
The a and t equations give
\[
 [z]=a(0)+(m-1/2)[a]+[ay]-2[h]\le 3u_0,\qquad
 (1/2+m)[t]\le[z].
\]
Finally $d\le W\le3a/2+z+t/2+2u$, which on integrating implies
$2d/3\le(3+3+3+4)u_0$, a contradiction.

## Equilibrium bounds

Let $H=p_*$ and $M=a_*$. We have
\[
 (2+m)h_*=M y_*,\quad c_*=(1+m)h_*+m y_*,
 \quad (1+m)c_*+mH=t_*=\frac{(1+m)M+mh_*}{2+m}.
\]
They imply $y_*\le1$, since otherwise $(1+m)^2h_*\le t_*$
would require $((2+m)(1+m)^2-m)h_*\le(1+m)M$, impossible for
$h_*>M/(2+m)$. Hence $h_*\le M/2$ and
$c_*\le M(1+m/((2+m)(1+m)))/(2+m)\le M/2$.
For $m\le1$, $M\le z_*\le 5M/2$, $t_*\le M$, and thus
$2M\le1-H\le6M$. Also
\[
 H r_*=(2+m)c_*=M+\frac{m}{1+m}(h_*-(2+m)H).
\]
For $R\le4$, $h_*/H\le M/(2H)\le(r_*+m(2+m)/(1+m))/2\le2+m$.
Consequently $d\le c_*+h_*+r_*\le M(1+1/H)$.
For $R\ge4$, $r_*\ge R-1-M\ge5/2$ and
$H r_*\le M+mh_* /(1+m)\le 5M/4$ for $m\le1$, so $H\le1/5$.

## Finite matrix test

Use exactly the error coordinates and matrix of the last section of the
[earlier proof](04_execution_trace.md). Denote the undiluted matrix by
$J(H,r,y,M)$ in the argument order of the function block in
[verify_unit.py](computations/verify_unit.py). Its entries are affine.
For a fixed choice of totals and rates we seek one positive definite Q
with $-QJ-J^\top Q+2mQ$ uniformly positive definite along the complete
trajectories. This implies exponential decay of the quadratic form
on errors relative to equilibrium. The errors are bounded throughout
negative time, so they vanish identically.

For $m\le1$ we may drop $2mQ$. When $0<d\le3$, let
$D=\min(5/2,1+19d/20)$. The pair $(r,y)$ lies in the polygon with vertices
\[
 (0,0),\quad (1+d,0),\quad (0,D),\quad (1+d-D,D).
\]
The pair $(H,M)$ lies in the convex hull of
\[
 (0,1/k),\quad (H_k(d),(1-H_k(d))/k),\quad
 H_k(d)=\frac{\sqrt{k^2d^2+4}-kd}{2},\qquad k=2,6.
\]
Indeed $M\ge dH/(1+H)$ and the latter concave curve crosses the
lines $M=(1-H)/k$ at the stated abscissae. Between the crossings
the curve lies above their chord. To the left the lower line suffices,
and points to the right of both crossings are excluded.

Divide the d interval at $30/19$, the breakpoint of D. Use the first
part in 32 equal intervals, splitting its first interval in half again.
On each of the resulting 34 closed intervals both polygons together are
covered by convex interpolation of the endpoint products. In detail,
each $H_k$ is convex and can be bounded above by interpolating upward
rounded endpoint values (rounded at $10^{-12}$, exactly one at zero).
The corresponding point on the line of slope $-1/k$ is interpolated
with the same weights as the regulator vertices. Shortening its abscissa
only moves towards $(0,1/k)$. Independent convex combinations for the
two polygons then give the claim. The checks at $d=0$ include a
semidefinite vertex. Every $d>0$ gives positive weight to a strictly
definite endpoint, hence strict decay for each fixed d.

For $R\ge4$, use the larger rectangle $r\ge1$, $0\le y\le5/2$ and
$0\le H\le1/5$, $(1-H)/6\le M\le(1-H)/2$.
For $m\ge1$ at any R use $r\ge0$, $0\le y\le5/2$, $0\le H,M\le1$
and keep $2Q$ in the test. In either unbounded region the checker
verifies that Q times the difference of the c and r basis vectors
is a positive multiple of $(1,1,1,1,1,0)^\top$. Increasing r therefore
adds a positive semidefinite rank-one term to the tested matrix.

Run [verify_unit_all.py](computations/verify_unit_all.py) with Python,
SymPy and assertions enabled. It reads [integer forms](computations/unit_all.json)
in upper triangular order, checks all 36 forms and 1104 vertex tests
by exact Schur complements, and checks the two unbounded directions.
Numerical optimization was used to find the matrices. The verification
is independent of the optimizer. This proof has not been formalized in Lean.

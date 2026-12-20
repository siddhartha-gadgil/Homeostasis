# A necessary adjoint equation at the last failure

Fix any positive reaction rates and totals. Use the prescribed
six-dimensional class, its Euclidean metric in the coordinates of
[153](153_periodic.md), the vector field f and its derivative L.
At zero growth use the exception of [04](04_execution_trace.md).

**Theorem.** If global convergence ever fails as growth varies,
there is a greatest failing growth rate $m_*\ge0$. At that parameter
take **any** minimal compact invariant set disjoint from equilibria.
Such a set exists. It supports all three of the following, possibly
on different orbits.

1. A nonzero bounded whole-line adjoint solution
   \[
        \dot z=-L^\top z,\qquad z^\top f=0 .
   \]
2. A nonzero bounded whole-line solution of the variational equation
   modulo the flow direction, or equivalently a bounded nonzero
   area solution $f\wedge w$ with $\dot w=Lw$.
3. A symmetric positive semidefinite matrix measure M of trace mass one
   with **full support on that set**, satisfying
   \[
     M f=0,\qquad
     \int\operatorname{tr}\!\left[
           (D_f P-LP-PL^\top)\,dM\right]=0
   \]
   for every symmetric polynomial matrix P. Here $D_f$ differentiates
   entries along f.

In particular one can prove global convergence for every growth
rate at fixed kinetics and totals by excluding the third condition
at every candidate for last failure. A strict sign of the tested
matrix on covectors normal to the flow suffices on each candidate
set. **P need not have a sign.** This differs from a contraction
test and from the nonnegative mean in [36](36_transverse.md).
Conversely the existence of such a measure supported on a compact
interior invariant set avoiding equilibria already implies failure.

## Closing a near return by changing growth

The bound of [40](40_diameter.md) and closedness of failures in
[35](35_gap.md) give the maximum. The omega set of a failing
orbit is interior and disjoint from equilibria by 04 and local
stability. Take a minimal subset by compactness. The same boundary
argument puts any minimal set under consideration in the interior.

The reasoning uses the connection between bounded solutions and
[exponential dichotomies](https://doi.org/10.1016/0022-0396(76)90042-5)
and the [shadowing approach to hyperbolicity](https://www.mathnet.ru/PresentFiles/34399/Moscow2022-2.pdf).
Here a finite-dimensional argument avoids any need for a closing
lemma with perturbations of the chemical laws.

On the chosen set take a recurrent point for the time-one map,
which exists by compactness and invariant probability. Write
$x_i=\phi_i(x_0)$ and take arbitrarily large integers n with
$x_n\to x_0$. At each $x_i$, $0\le i<n$, take the small affine
disk normal to $f(x_i)$ with coordinate space $V_i=f(x_i)^\perp$.
For the final target use the disk at $x_0$. For growth $m_*+\delta$
map disk i to the next disk by flowing for time close to one.
Write $G_i^\delta$ for these maps in centred coordinates. Their
domains include a common small disk, times are between $1/2$ and
$3/2$, and their first two derivatives are uniformly bounded.
Indeed the derivative of the target hyperplane equation in time
at an exact hit is $|f|^2$ for the unnormalized normal, uniformly
positive. Compactness and the implicit function theorem cover also
the last near hit and small changes of growth.

On the cyclic direct sum define
\[
 (\mathcal F^\delta v)_{i+1}=v_{i+1}-G_i^\delta(v_i),
 \qquad T_n=D\mathcal F^0(0).
\]
At zero growth **increment**, only the final entry of
$\mathcal F^0(0)$ can be nonzero, and it tends to zero.
In either the block maximum or block sum norm the derivative
differs from $T_n$ by at most $C(\|v\|_\infty+|\delta|)$.
For either norm the inverse norms of $T_n$ must tend to infinity,
counting singularity as infinity. Otherwise on a subsequence the
map $v\mapsto v-T_n^{-1}\mathcal F^\delta(v)$ is a contraction
on a small fixed ball and maps it into itself. First choose the
radius to make the derivative norm below half, then take n large
and $\delta>0$ so small that even $Cn\delta$ is negligible.
The fixed point gives a periodic orbit at larger growth. All
segments stay in the interior and away from equilibria by the
uniform flow estimates and nonvanishing of f on the original set.
This contradicts maximality, including if $m_*=0$.

## Two limits and a matrix identity

The maximum norm assertion gives cyclic vectors of maximum norm
one with $T_n v\to0$ uniformly. The sum norm assertion gives,
by duality, the same for $T_n^\top$ and cyclic covectors. Translate
each sequence to centre an index attaining norm one. On each fixed
window the base points tend along a subsequence to a true orbit
in the set, since the single join error tends to zero. Extract
limits diagonally on the integers. In the vector case the result
obeys $v_{i+1}=\Pi_{i+1}D\phi_1(x_i)v_i$, where $\Pi$ denotes
normal projection. In the covector case
\[
 z_i=\Pi_i D\phi_1(x_i)^\top z_{i+1}
     =D\phi_1(x_i)^\top z_{i+1}.
\]
The last equality uses $D\phi_1 f_i=f_{i+1}$.
Interpolation over each unit interval gives the claimed bounded
adjoint and bounded normal variation. For the latter propagate
the initial vector without projection and wedge with f. The only
discarded multiples are multiples of f, whose norm is bounded
above and below on the set.

For $\epsilon>0$ push the matrix density
$e^{-\epsilon |t|}z(t)z(t)^\top dt$ onto the base orbit and divide
by its total trace. It is finite and nonzero. Differentiate
$z^\top P z$ and integrate by parts. The absolute value in the
matrix identity after normalization is bounded by
$\epsilon\sup\|P\|$. A weak limit gives M. Its trace support is
invariant. Indeed translating time by any fixed s changes the
weight by factors between $e^{-\epsilon |s|}$ and
$e^{\epsilon |s|}$, and the norms of the adjoint propagator and
its inverse are uniformly bounded over that interval. Thus the
translated trace and the trace dominate each other up to fixed
factors on every nonnegative continuous test. Minimality gives
full support.

In particular if $P$ is constant the matrix $\int L^\top dM$ is
skew-symmetric. The two chemical inputs cannot both disappear
from this test measure. In fact for $e_i$ the coordinate columns,
\[
 \int (e_c-e_r)^\top dM(e_c-e_r)
       +(e_h-e_a)^\top dM(e_h-e_a)>0 .
\]
To see this, on each unit interval of the adjoint trajectory the
integral of these two squared differences controls the squared
initial norm by [153](153_periodic.md) and compactness of the
unit normal bundle. Apply the estimate before taking the weighted
limit.

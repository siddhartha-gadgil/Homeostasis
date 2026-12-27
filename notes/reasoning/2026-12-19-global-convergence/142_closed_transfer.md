# Slow growth with unrestricted phosphotransfer kinetics

**Theorem.** Normalize time by $F=1$. There is an $\epsilon>0$ such
that
\[
 \max_{G\in\{A,B,C,D,N,O\}}|G-1|\le\epsilon,\qquad 0\le m\le\epsilon
\]
imply global convergence for all $J,I,b,k,E,R>0$, with the boundary
convention of [04](04_execution_trace.md).

The lifetime of the transfer complex in the closed system is
$1/(I+J)$ and the probability of phosphate delivery per encounter
is $J/(I+J)$. Both can be chosen independently over their full
ranges, independently also of association and protein abundance.
The small growth bound is uniform in these choices. It does not
estimate a cellular growth rate or give a uniform relaxation time.

## The missing closed square

At the exact seven equal rates, allow $I=0$ as well. Work at zero
dilution above threshold with the deviations and generators of
[111](111_slow_growth.md), writing $g=br_*$ for its q. We have
$ky_*=1$. For $J\ge1$ use [141](141_moving_capture.md), and for
$0<J\le1,\ g\ge1$ use the strong ball in 111. On the remaining
square use the norm
\[
                   \|x\|=\max_i |v_i x|.
\]
The rows $v_i$ are the first six integers of each data row divided
by its last integer. The [checker](computations/verify_closed_transfer.py)
verifies the following three lists with python-flint.

| $J$ | $g$ | rows | distinct nonzero targets |
|---|---|---:|---:|
| $[0,1/8]$ | $[0,1/4]$ | [425](computations/closed_transfer_small.json) | 2657 |
| $[1/8,1]$ | $[0,1/4]$ | [531](computations/closed_transfer_middle.json) | 2807 |
| $[0,1]$ | $[1/4,1]$ | [146](computations/closed_transfer_upper.json) | 679 |

The rows span. For each row v the images
\[
 v(1+H),\quad v(1+Q),\quad v(1+U),\quad
 v(1+(M_J+gP)/100)
\]
belong to the symmetric convex hull of the rows. Here 1 denotes
the identity. The last test uses the four corners, sufficient by
affinity. For each distinct nonzero integer target with denominator
the checker solves on the supplied independent signed rows, checks
all six coordinates and checks nonnegative weights with sum at
most one after denominator adjustment. Symmetry supplies zero.

For reproducibility of the idea, start with W of 111 and coordinate
rows scaled by $3/5$. Close under the three resets, prune, and add
steps of length $2/5$ at violations of the tangent inequalities.
In the small rectangle it helped to seed the iteration with a
five-dimensional approximation. Use rows with $v_c=v_r$, so c
enters only through $c+r$. Start with W, the first four coordinate
rows and the sums $c+r,a+z+t+h$ (all except W scaled by half).
Close under the H reset and take steps
\[
 v\longmapsto
 \frac{v(1+2M_0/5)}{1-|v_z-v_r|/25}.
\]
This allows a disturbance of size $1/10$ in the $z-r$ direction
on the unit ball. Adjoin the row $c/2$ and resume the six-dimensional
search. Only the final rational tests enter the proof.

By duality each tested map is nonexpanding. Convex combination
therefore gives a nonexpanding short step of the frozen deviation
generator at each interior point. At a positive norm maximum on
a compact interior invariant set, the active signed rows have
zero derivative. The step preserves the minimal face through
the normalized maximizer, giving a nonzero kernel vector by
averaging iterates as in 111. Its kernel calculation applies for
every $J>0$ and excludes such a vector. The identical argument
on the compact closure of a bounded whole-line solution excludes
nonzero such solutions of the equilibrium linearization.

## Uniformity

Normalize $E=F=1$ and suppose failures approach the equal rates
with $m\to0$. By [110](110_fast_complex.md) pass to a limit with
positive finite $J,b,k,R$ and finite $I\ge0$. Apply the last
section of 111. At and below threshold its boundary argument
works unchanged since $J>0$ preserves the irreducible cycle.
Above threshold the shifted bound keeps all limiting complete
orbits interior. The result just proved forces the omega sets
to shrink to the equilibrium, so normalizing by their maximum
error would give a forbidden bounded whole-line solution of
the linearization. This proves the theorem.

## Lean coverage

[Dual.closed_transfer](lean/DualGlobal.lean) treats the exact equal
centre at zero growth, positive rates and $R>1/k$. All admissible
trajectories approach a positive equilibrium with free OmpR-P equal
to $1/k$. The conclusion includes uniform attraction on compact sets
of admissible starts and Lyapunov stability on the totals class.
The exceptional fully phosphorylated boundary state is excluded.
This allows independent choices of positive lifetime and delivery probability
strictly between zero and one. The neighbourhood
in the six rate ratios, positive slow growth and zero dissociation
require further formalization.

[DualBody](lean/DualBody.lean) proves that taking the polar preserves
the convex body conditions. The tube lemma applied to the pairing
gives a neighbourhood of zero and testing both signs of the coordinate
vectors bounds the polar. [DualStep](lean/DualStep.lean) transfers
the checked transposed Euler steps to the original field.
[DualBox](lean/DualBox.lean) interpolates the four corners.
[DualClosed](lean/DualClosed.lean) uses the closed balance to set
$L=1$ and joins this square to the strong capture and fast delivery cases.

Run `bash check_chemical.sh --dual` from the Lean directory. The
[generator](computations/emit_dual.py) reconstructs rational coefficients
from the supports. The Lean kernel checks the images of all 1,102
rows under seven maps, including repetitions and zero images.

[Dual.closed_output](lean/DualOutput.lean) joins this theorem with
`Critical.critical_relaxation`. For every positive regulator total
the whole state converges and the output limit is $\min(R,1/k)$.
Only above threshold does this exclude the initial state with all
EnvZ and OmpR free and phosphorylated.

# Slow growth with unrestricted dissociation of the transfer complex

**Theorem.** In [physical notation](04_execution_trace.md) there is
an $\epsilon>0$ such that if
\[
  \max_{G\in\{A,B,C,D,O,J,N\}}|G/F-1|\le\epsilon,\qquad
                    0\le m/F\le\epsilon ,
\]
then global convergence holds for **all** $b,k,I,E,R>0$.
Use the closed boundary convention of 04.

In particular I can be arbitrarily small. In a closed system the
fraction of exits from the transfer complex that deliver phosphate
is $J/(I+J)$, which can approach one here. The comparable open set
of [59](59_open_polytope.md) required I close to F, though it
permitted every growth rate. The proof combines a closed polyhedral
argument with the bounded parameter region of [110](110_fast_complex.md).

## The closed centre

Set $A=B=C=D=F=O=J=N=1$ and $m=0$. Here allow even $I=0$.
The boundary and equilibrium arguments of 04 remain valid. In
particular at a zero of r on a complete nonnegative trajectory,
h must vanish, forcing a or y zero, either of which forces c zero.
Above the threshold $R>1/k$ let a star denote the unique positive
equilibrium. Use
\[
 x=(a,z,t,h,c,r)^\top
\]
for deviations from it, with $p=-a-z-t-h-c,\ y=-h-c-r$.
Use hats for actual concentrations. In contrast to the choice of
transfer secant in [58](58_polytope.md), take
\[
 b(\hat p\hat r-p_*r_*)=q p+b\hat p r,\qquad q=b r_* .
\]
Thus it is the equilibrium free regulator which sets the fixed
coefficient. Since $ky_*=1$, the exact deviation equation is
\[
 x'=Tx,\quad T=M_J+qP+b\hat p Q+k\hat a H+IU ,
\]
where, writing $e_i$ for coordinate columns,
\[
\begin{aligned}
 M_J x&=(z-2a+2h,\ a+t+Jc-2z,\ z-2t,\ a-2h,\ -Jc,\ h)^\top,\\
 Px&=(e_c-e_r)p,\quad Qx=(e_c-e_r)r,\quad
 Hx=(e_h-e_a)y,\quad Ux=(e_r-e_c)c .
\end{aligned}
\]

The [checker](computations/verify_slow_growth.py) verifies two
symmetric convex hulls of full dimension. In each ball the maps
$\mathrm{Id}+H,\mathrm{Id}+Q,\mathrm{Id}+U$ are nonexpanding.

* For $0\le q\le1$ use the [189 opposite pairs](computations/slow_growth_weak.json).
  The maps $\mathrm{Id}+(M_1+qP)/100$ preserve the ball by checking
  both endpoints.
* For $q\ge1$ use the [160 opposite pairs](computations/slow_growth_strong.json).
  The maps $\mathrm{Id}+P$ and $\mathrm{Id}+(M_J+P)/100$ preserve
  this ball, the latter even for $0\le J\le1$ by the endpoint checks.

The generator lists were found by starting at the coordinate
axes normalized to weight six under $W=(3/2,1,1/2,2,1,1)$,
closing under the unscaled reset maps and adjoining Euler steps
of length $2/5$ for failed tangency tests, pruning redundant
generators. All final data are integers after common scaling.
For each of the 737 and 636 distinct nonzero images respectively,
the checker recovers rational weights from the supplied indices,
checks every coordinate and verifies nonnegative weights of sum
at most one after accounting for the factor 100. Zero is in each
ball by symmetry.

By convex combination $\mathrm{Id}+\delta T$ preserves the
appropriate ball for sufficiently small $\delta>0$ at every
point. The face maximum argument of 58 applies verbatim on a
compact interior invariant set. In detail, at a positive maximum
of the norm normalize the vector to the boundary. Every active
supporting functional has zero derivative along the orbit. Thus
the step takes this vector into its minimal face, and by relative
interiority it takes that whole face into itself. Cesàro averages
give a fixed point there, so T has nontrivial kernel.

But $WTx=k\hat a y/2$ forces $y=0$ in the kernel. Then
$z=a,\ t=h=a/2,\ c=a/(2J)$ by the balances, and
$p=-a-z-t-h-c,\ r=-h-c$. The equation
$q p+b\hat p r=(I+J)c$ forces $a=0$, hence every entry vanishes.
This contradiction proves that every such set consists of the
equilibrium alone. The same reasoning rules out a nonzero bounded
whole-line solution of the equilibrium linearization by taking
its compact orbit closure and using equilibrium values in T.
The strong case also proves the closed assertion for $0<J\le1$
whenever $br_*\ge1$, keeping the other seven named rates equal.

## Uniform passage to slow growth

Take failures with $F=E=1$, the other seven ratios tending to
one and m tending to zero. By 110 take convergent parameters with
positive limiting k, b, R and finite $I\ge0$. Use the compact
omega sets on the prescribed totals as in 04.

If the limiting total is at or below the closed threshold, the
shrinking and projection proof of 04 applies. For clarity, at the
boundary the six coordinates $(a,z,t,h,c,r)$ have an irreducible
Metzler linearization even when $I=0$. The edges
$z\to a\to h\to r\to c\to z$ remain, as do both directions
between z and t. The critical left row W or the strict inequality
in its a entry below threshold gives the same spectral splitting.
The rest of the argument uses only smooth parameter dependence,
compactness and uniqueness of the equilibrium on each omega set.

At a strictly superthreshold limit, all translate limits from
these sets are interior. Indeed the [shifted bound](06_logarithm.md)
gives the absolute weighted sum of 04 at least $R-S$ where S
is the current closed set point. This excludes the only possible
boundary point of a limiting complete orbit. The same applies to
the positive equilibria. Consequently those equilibria converge
to the limiting positive equilibrium, and the whole omega sets
shrink to it by the closed centre result and compactness of
translated trajectories. Otherwise a translated limit through
a point staying away would give a compact interior invariant set
containing such a point.

Finally divide deviations from the current equilibrium by their
positive maximum norm on the omega set and take complete orbits
through maximizing points. The normalized derivatives are bounded
by the mean value theorem. On compact time intervals a subsequence
converges to a bounded whole-line solution of the limiting
linearization, of norm one at zero. This contradicts the closed
linear conclusion and proves the theorem.

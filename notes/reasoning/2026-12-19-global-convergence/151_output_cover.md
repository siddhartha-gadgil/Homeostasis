# Global convergence uniformly over transfer kinetics, abundance and growth

**Theorem.** Normalize time by $F=1$. There exists $\epsilon>0$
such that
\[
          \max_{G\in\{A,B,C,D,N,O\}}|G-1|\le\epsilon
\]
suffices for global convergence for every $J,I,b,k,E,R>0$
and $m\ge0$, with the closed boundary convention of
[04](04_execution_trace.md).

At positive growth the same unique output is reached from every
nonnegative starting state. This justifies using equilibrium predictions
for a growing population in the deterministic dilution model even if
the lifetime and success probability of the transfer complex, protein
abundances and growth rate vary together. There is no ordering of
these scales. The width of the six-ratio neighbourhood and a time to
reach equilibrium are not estimated. The result makes no assertion
that measured cellular rates meet the hypothesis.

## Completing the cover

Work first at the equal centre and positive growth. By
[149](149_envelope.md) and [144](144_quarter.md) it remains to treat
$1/50<J<1/4$ and $g=br_*<1/4$. We give a norm estimate on prescribed
totals for this entire remaining region, allowing also $I=0$.
Write $L=ky_*\le1$, $j=\max(J,g)$ and $q=\min(J,g)$. Use the
change of variables in [143](143_output_rows.md) when $g>J$.

Use [150](150_output_tiles.md) for $L\le7/8$, and also for
$j\le1/16$ and $L\le9/10$. Use [146](146_output_product.md)
if $J\le3/100$ in the remaining cases. This leaves the following
three prisms, each with $0\le q\le j$.

|fixed rows|j|L|opposite pairs|distinct nonzero images|
|---|---|---|---:|---:|
|[band1](computations/output_rows_band1.json)|1/8–1/4|7/8–1|1375|11690|
|[band2](computations/output_rows_band2.json)|3/100–1/16|9/10–1|410|3886|
|[band3](computations/output_rows_band3.json)|1/16–1/8|7/8–1|1125|9752|

Use the 29 moving slopes of 143 without change. The
[checker](computations/verify_output_rows.py) verifies by rational
arithmetic that the fixed rows span, their symmetric hull contains
both auxiliary images at both endpoints of $1-L$, and all three
resets preserve it. Except for the moving row of slope zero and its
negative, the fixed rows step into the hull under right multiplication
by $\mathrm{Id}+(M_{j,L}+qP)/100$ at each vertex of the prism.
These are the two j endpoints with $q=0,j$ and both L endpoints.
Affinity and 143 therefore give decay of the deviation norm at least
as fast as $\exp(-mt)$, including for the equilibrium linearization.

For discovery in bands 1 and 3, supplement W and the auxiliary
images by scaled coordinate rows and scaled $W-d/8$ for all slopes
d and for $d=u$. The two factors respectively are $(0.8,0.83)$
and $(0.63,0.72)$. For band 2 use instead the exact product rows
of 146 scaled by $0.91$ and the row $0.58c$. Close under resets
and add steps of length $2/5$ at failed tangencies, discarding
redundant rows. Only the final files enter the proof.

## Passage to a single neighbourhood

Otherwise take failures tending to the equal centre. By 142, 144
and 149 we may keep growth bounded below by a positive constant
and J in a compact subinterval of $(1/50,1/4)$. Normalize $E=1$.
By [110](110_fast_complex.md) pass to a limit with finite positive
$b,k,R,m$ and finite $I\ge0$. For limiting $g\ge1/4$ the same
exponential estimate follows from 144 and 139. At positive growth
the production terms ensure interiority even at zero I.

As in [141](141_moving_capture.md), limit points of the omega
sets lie on bounded complete trajectories of the limiting equations
on prescribed totals. Applying the exponential estimate from times
tending to minus infinity forces each to be the equilibrium. Thus
the omega sets shrink to it. If nontrivial, translate each trajectory
in its omega set to a point of maximum equilibrium deviation and
divide the deviations by that maximum. Compactness on bounded
time intervals gives a bounded whole-line solution of the limiting
linearization with unit size at zero. The same estimate rules it out.
Zero growth was already included in [142](142_closed_transfer.md).

## Formalization update

[279](279_center.md) completes the Lean proof at equality for positive
rates and growth and the positive closed branch above threshold. It
also formalizes the perturbation result over compact positive families.
The final passage here to a common radius over unrestricted scales
is stronger.

# All growth with a quarter-rate test on any of three transfer parameters

**Theorem.** With $F=1$ there exists $\epsilon>0$ such that
\[
 \max_{G\in\{A,B,C,D,N,O\}}|G-1|\le\epsilon,\qquad
 \max(J,I,b(R-E-1/k))\ge1/4-\epsilon
\]
imply global convergence at all growth rates, with the closed
boundary convention of [04](04_execution_trace.md).

**At the equal centre**, write $g=br_*$ at a positive equilibrium.
Either $J\ge1/4$ or $g\ge1/4$ suffices. When $J,g\le1/4$ it suffices
that
\[
                        I\ge(1-4J)(1/4-g).
\]
For $J\le1$ on the prescribed totals the error norm decays at
least as fast as $\exp(-mt)$ for $m>0$ in these cases.

Delivery, return without delivery and capture are different
processes. A sufficiently fast rate of any one of the three
removes the need to control the other two. Capture depends on
unphosphorylated free OmpR, so the abundance test is conservative.
In particular there is no requirement that a fast catalytic
step be used often, or that a large fraction of encounters be
productive. The numerical factor is sufficient and has no
established biological or dynamical status as a threshold.

## Two complementary tests

Use [143](143_output_rows.md) and its extension of 139. At the
centre the missing rectangle for $J\ge1/4$ is
\[
             1/4\le J\le1,\quad 0\le g\le1/4 .
\]
We know $0<L=ky_*\le1$. The [checker](computations/verify_output_rows.py)
now includes two more tests, checked by exact rational combinations
as in 143. In both use $B=M_{J,L}+gP$ and the same three resets.

* For $L\in[0,7/8]$ use the [444 opposite pairs](computations/output_rows_far.json)
  as **columns** generating a fixed symmetric ball. It spans,
  and the resets and $1+B/100$ preserve it. The checker tests
  the eight corners of the parameter box and verifies 4683
  distinct nonzero targets in total. The starting directions
  for the search were the six scaled axes of 139.
* For $L\in[7/8,1]$ use the [637 opposite pairs](computations/output_rows_near.json)
  as **rows** with the same moving face through W as in 143.
  The slope tests there hold on the entire cube. The fixed
  rows pass the same tests as in 143 with $s=0,1/8$ for the
  two auxiliary images and the new L endpoints for the drift.
  There are 5189 distinct nonzero targets. For discovery we
  supplemented W and the auxiliary images with the coordinate
  rows scaled by $4/5$ and $0.83(W-d/8)$ for the 29 slopes.

These give the same nonexpansion conclusion, so 143 proves the
estimate and convergence. For $J<1/4,\ g\le1$ take $\lambda=4J$
in the scaling of 143. Then $J'=1/4$, $g'=4Jg$ and
\[
 I'=I+(1-4J)(g-1/4+v)\ge0
\]
under the stated tests. The time dependence of v causes no
problem because the norm allows any nonnegative return rate.
Use 139 for $g\ge1$ and [141](141_moving_capture.md) for $J\ge1$.

## Uniformity

Use exactly the compactness argument of 141, allowing any of
the three inequalities along the sequence of failures. The
limiting centre has positive J by [110](110_fast_complex.md)
and may have zero I, allowed throughout the proof. At zero
limiting growth [142](142_closed_transfer.md) applies. At positive
limiting growth and $J\le1$ the limiting positive equilibrium
satisfies $g\ge b(R-E-1/k)$ since $h_*+c_*\le E$ and $ky_*\le1$.
Thus the limiting exponential estimate applies in every case,
also to the equilibrium linearization. As in 141 this first
shrinks the omega sets and then contradicts a normalized
whole-line limit.

## Lean proof at the equal reference rates

[FaceQuarter](lean/FaceQuarter.lean) joins the three moving row
families and the fixed column family. The result for positive rates
covers all positive growth rates and zero growth above threshold
on the admissible starts. The six-ratio neighbourhood and zero
dissociation remain separate arguments.

The proof uses the polar construction in [142](142_closed_transfer.md).
In a moving family let $s$ run from zero to one as the output
decreases from the upper to the lower endpoint of its interval.
The vertices and the Euler operator are affine in $s$. The
[generator](computations/emit_face.py) gives three lists of signed
coefficients per image. Each has absolute sum at most one. Interpolate
these lists using the weights $(1-s)^2,2s(1-s),s^2$. Both sides
of the image identity are homogeneous cubics in $(1-s,s)$ after
multiplication of the quadratic target by $(1-s)+s$.
[FaceTest](lean/FaceTest.lean) checks the four coefficients and
proves membership by convexity. [FaceStep](lean/FaceStep.lean)
proves the transpose identity and the passage to the original field.
The solver and its choice of supports are outside the trusted proof.

[FaceReturn](lean/FaceReturn.lean) gives the scaling and the bound
in terms of protein totals. In particular, by
[FaceExit](lean/FaceExit.lean), $J+I\ge1/4$ suffices for arbitrary
abundances in this domain. A short residence time suffices even
when few complexes deliver phosphate. The number is a sufficient
condition for the model, without an empirical calibration.
Run `bash check_chemical.sh --face` from the Lean directory.

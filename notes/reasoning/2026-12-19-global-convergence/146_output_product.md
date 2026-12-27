# An explicit slow-delivery test near the closed set point

**Theorem.** Keep the seven equal rates of [144](144_quarter.md).
For any positive growth, $0<J\le3/100$ and $L=ky_*\ge3/4$
imply global convergence for arbitrary $b,k,I,E,R>0$. On the
prescribed totals some norm of the error decays at least as
fast as $\exp(-mt)$. At zero growth apply 142 directly.

The amount of free OmpR-P in the predicted equilibrium must be
at least three quarters of its closed set point. The scalar
equilibrium reduction can test this condition without integrating
the dynamics. The theorem establishes convergence to that prediction.
It does not bound the loss of output as growth increases. In
contrast with the small-J conclusion of [78](78_uniform_transfer.md)
this test has a numerical cutoff and requires a condition on
the output and equality of the seven rates.

## A product bound on the fixed rows

Use the moving slopes of [143](143_output_rows.md) unchanged.
Take $g\le1$ since 139 covers larger g. The
[checker](computations/verify_output_rows.py) verifies the
[74 fixed rows](computations/output_rows_product.json) using
395 distinct targets. As in 143 they span, and the two auxiliary
images fit at the endpoints $s=0,1/4$. The fixed hull is closed
under all four resets for H, Q, U **and P**. Its rows except
$\pm W$ pass the Euler test for $M_{J,L}$ at $J=0,3/100$,
$L=3/4,1$. Consequently those rows admit a short step for
$M_{J,L}+gP$ by convex combination. For the moving rows including
W we still use the joint slope test for that sum, since P
separately is only checked on the fixed list. The argument of
143 now applies.

For discovery take rows v with $v_c=v_r$, which depend on the
two coordinates only via $w=c+r$, and one row $3c/5$. On the
fixed unit ball this bounds $|c|$ by $5/3$, so the forcing $Jc$
in the z and w equations has absolute value at most $1/20$.
For a projected row the outward contribution is at most
$|v_z-v_r|/20$. Accordingly at a failed tangency test we added
\[
              \frac{v+(2/5)v M_{0,L}}{1-|v_z-v_r|/50}.
\]
The P and Q images of $3c/5$ are $-3(a+z+t+h)/5$ and $3w/5$,
respectively. Include these from the start. For each auxiliary
row with unequal c and r coefficients first subtract its
multiple of $3c/5$ and divide by the remaining cost allowance.
Only the final six-dimensional tests enter the proof.

[Face.slow_high](lean/FaceMerge.lean) verifies the stability and
prescribed-total estimate for positive rates, given the steady
state and its totals. [FaceProductBox](lean/FaceProductBox.lean)
uses a half step so the capture reset on fixed rows and the drift
can be verified together. Run `bash check_chemical.sh --face`.

# Eight nearly equal rates at every growth rate

**Theorem.** Normalize time by $F=1$. There is an $\epsilon>0$
such that
\[
        \max_{G\in\{A,B,C,D,J,N,O\}} |G-1|\le\epsilon
\]
implies global convergence for all $m\ge0$ and $I,b,k,E,R>0$.
Use the closed convention of [04](04_execution_trace.md).
At the exact centre on the prescribed totals and $m>0$ a norm
of the error decays at least as fast as $\exp(-mt)$.

**Additional range.** With $A=B=C=D=F=N=O=1$ one may take
any $0<J\le1$ when $g=br_*\ge1$ at a positive equilibrium.
The same exponential estimate holds. For example $b(R-E-1/k)
\ge1$ suffices at every growth rate by $y_*\le1/k$ and
$c_*+h_*\le E$.

Thus the transfer complex can dissociate almost immediately or
almost always deliver its phosphate in the closed system. Even
the timescale of delivery can be arbitrarily long in the additional
range. This compares mechanisms at fixed protein totals and also
permits the totals to vary independently. The comparability of the
other first-order rates remains a substantive assumption.

## Unequal weights at the two binding steps

Use the secant of [111](111_slow_growth.md), retaining g as the
fixed coefficient of the sensor deviation. In coordinates
$(a,z,t,h,c,r)$ the generator is
\[
 M_{J,L}+gP+b\hat p Q+k\hat a H+IU-m\,\mathrm{Id},\qquad
 M_{J,L}x=
 \begin{pmatrix}
 z-(1+L)a+2h\\a+t+Jc-2z\\z-2t\\La-2h\\-Jc\\h
 \end{pmatrix}.
\]
Here $L=ky_*$ and hats denote actual concentrations. We have
$0<L\le1$ at the centre and in the additional range by
[59](59_open_polytope.md). Indeed the sufficient polynomial
comparison there reduces at $J=1$ to
$(2+m)(1+m)^2-m-(1+m)(2+m)=m(1+3m+m^2)$,
and decreasing J only improves it.

The [checker](computations/verify_equal_growth.py) verifies both
norm balls with python-flint and assertions enabled. Both are
preserved by the resets $\mathrm{Id}+H,\mathrm{Id}+Q,\mathrm{Id}+U$.

* For $0\le g\le1$ the [100 opposite pairs](computations/equal_growth_weak.json)
  give a ball preserved by $\mathrm{Id}+(M_{1,L}+gP)/100$.
  The checker verifies 552 distinct nonzero images.
* For $g\ge1$ use the [146 opposite pairs](computations/equal_growth_strong.json).
  Both $\mathrm{Id}+P$ and $\mathrm{Id}+(M_{J,L}+P)/100$
  preserve the ball for every $0\le J\le1$.
  There are 825 distinct nonzero images.

Only the endpoints of L and g or J need testing by affinity.
All representations are checked over the rationals including
their signs, all coordinates and the total cost. For discovery
we used the Euler and reset construction of 111, with initial
axis lengths $(4,6,6,3,6,6)$ in place of $(4,6,12,3,6,6)$.
In particular the ATP-bound direction no longer saturates W.
This matters for rapid capture. Starting at $t=1$ with all
other error coordinates zero, reset c to $-1$ at fixed w.
With $J=L=1$ and dissociation omitted, initially $z'=a'=0$
and $z''=-1$, hence $a'''=-1$, regardless of g.
A ball with W as a support at this point and allowing both
values of L would require $a\ge0$ on the whole W face by
[131](131_switch_floor.md). Reducing that initial direction
avoids imposing this incompatible face condition.

## Convergence and perturbation

The reset and step tests give nonexpansion of sufficiently short
Euler steps of the full generator without dilution. For positive m
the exponential estimate and the argument on complete trajectories
of the omega set are as in [129](129_nine_rays.md). At zero growth
use 04 at or below threshold. Above threshold apply the minimal
face argument of 111. Its kernel contradiction still holds for
$0<J\le1$ since $Jc=h$ gives the same signs.

For nearby rates, [59](59_open_polytope.md) gives $L\le L_0$
because the polynomial above has strictly positive coefficients
in degrees one through three. Use the centre certificate at $L/L_0$
and the same g. The only discrepancy is a bounded matrix of order
the distance to the centre, since $L_0$ is smooth there and the
unbounded binding and dissociation terms are unchanged. The two
norms are fixed, so the argument of [138](138_affine_costs.md)
absorbs this perturbation into dilution above the slow-growth
cutoff of 111. Below that cutoff 111 itself applies, uniformly
over all remaining parameters.

## Lean coverage

[EqualGlobal](lean/EqualGlobal.lean) proves the exact centre and the
additional range, including the sufficient test on totals. The result
covers positive growth with arbitrary positive totals and zero growth
above the threshold with the usual exclusion of the boundary equilibrium.
The nearby-rate extension remains a separate analytical argument.

Use `bash lean/check_chemical.sh --affine` from this directory after
the library build. The [generator](computations/emit_equal.py) recovers
the signed decompositions from the two support files. Lean verifies all
images including repeated and zero images, both spanning conditions and
the [operator identities](lean/EqualOperators.lean). The two bodies share
the proof of the [unequal-rate price estimates](lean/AffineCheck.lean)
with constant prices. The [reference functional](lean/AnyWitness.lean)
works for any positive rates, independently of which invariant body is
used for the error dynamics.

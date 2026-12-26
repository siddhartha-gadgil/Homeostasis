# A single polyhedral norm for all totals, dilutions and association rates

**Theorem.** In [physical rate order](04_execution_trace.md), scale
time to $A=1$. Assume
\[
 \boxed{\quad C=B,\quad F=D,\quad N=O,\qquad
 \tfrac12\le B\le1,\quad 1\le D\le6,\quad
 1\le O\le\min(D,3/2),\quad I\ge D,\quad 0<J\le B .\quad}
\]
Allow **all** $b,k,E,R>0$ and $m\ge0$ independently.

* For $m>0$ every nonnegative start converges to the unique positive
  equilibrium. On the class of prescribed totals the error norm
  defined below decays at least as fast as $\exp(-mt)$.
* For $m=0$ prescribe the conserved totals. At $R\le1/k$ all starts
  converge to the boundary equilibrium. Above that threshold every
  start except the stationary boundary point converges to the positive
  equilibrium.

In particular all nine first-order constants can be equal with
arbitrary, unrelated association rates. The same conclusion holds if
just I increases and J decreases from that common value by arbitrary
factors. The [uniform neighbourhood result](43_open_rates.md)
allows perturbations in all rate directions near equality but requires
control of the relative association rates. This theorem uses an
explicit lower-dimensional family instead. It includes arbitrarily
small positive J and arbitrarily large I, with a common certificate.
Lean verifies the dynamics at every nonnegative growth rate. The
closed system uses a separate argument above threshold.

## Why these rates

The [boundary classification](04_execution_trace.md) applies. With the
three paired equalities in the box,
$\alpha=CF/(B(D+F))$, $\theta=D/(D+F)$ and $\beta=O/(N+O)$
are all $1/2$. The set point is $1/k$. The same weight
\[
                     W=\tfrac32 a+z+\tfrac12t+2h+c+r
\]
therefore applies across this family. For positive dilution we need
$L=k y_*\le1$ at equilibrium. The balances give
\[
 Bz_*=(1+m)a_*+mh_*,\qquad
 \frac{D Bz_*}{2D+m}=Ft_*=(J+m)c_*+mp_*
              \ge (1+m/J)(O+m)h_* .
\]
Since $L=(2O+m)h_*/a_*$, the desired bound follows from
\[
 (2D+m)(1+m/J)(O+m)-Dm-D(1+m)(2O+m)\ge0.
\]
Indeed $J\le1$ and replacing it by one gives
$m((1+m)(D+O+m)-D)\ge0$. At zero dilution a positive equilibrium
has $L=1$ exactly.

## The norm and its generators

On the prescribed class subtract the positive equilibrium. Use the six
deviations in order $x=(a,z,t,h,c,r)^\top$, and set
$p=-a-z-t-h-c,\ y=-h-c-r$. For physical concentrations use a
superscript abs. Write $e_s$ for a coordinate vector. The error
equation is
\[
 x'=\left(M+b r^{\rm abs}P+b p_* Q+k a^{\rm abs} H
                   +(I-D)U-m\,\mathrm{Id}\right)x ,
\]
where
\[
 \begin{aligned}
 Px&=(e_c-e_r)p,& Qx&=(e_c-e_r)r,&
 Hx&=(e_h-e_a)y,& Ux&=(e_r-e_c)c,\\
 Mx&=\begin{pmatrix}
 Bz-(1+L)a+2Oh\\
 a+Dt+Jc-2Bz\\
 Bz-2Dt\\
 La-2Oh\\
 -(D+J)c\\
 Oh+Dc
 \end{pmatrix}.
 \end{aligned}
\]
This is the exact secant expansion using
$\Delta(pr)=r^{\rm abs}\Delta p+p_*\Delta r$ and
$\Delta(ay)=y_*\Delta a+a^{\rm abs}\Delta y$.
All coefficients outside M except dilution are nonnegative, with no
upper bounds required.

Use as unit ball K the convex hull of the 32 integer columns in
[verify_polytope.py](computations/verify_polytope.py) and their
negatives. The columns span the six-dimensional space. The checker
verifies the following condition for each listed column v and
each tested generator G:
\[
                   Gv=\sum_{w\in\mathcal V}\lambda_w(w-v),
       \qquad \lambda_w\ge0,\qquad \sum_w\lambda_w\le13 ,
\]
where $\mathcal V$ includes both signs. The negative column then
works by symmetry. Equivalently for this purpose,
$\mathrm{Id}+G/13$ maps K into K. Besides $P,Q,H,U$, the generators
are the 32 parameter vertices for M:
\[
 (B,J)\in\{(1/2,0),(1/2,1/2),(1,0),(1,1)\},\quad
 (D,O)\in\{(1,1),(6,1),(6,3/2),(3/2,3/2)\},\quad
 L\in\{0,1\}.
\]
The three sets are independent and M is affine, so convexity
proves the inclusion for every allowed M. A zero J here is only
an endpoint in the linear test. The 1,152 checks use SciPy to
suggest supports and SymPy to solve on the selected supports and
verify each identity and sign over the rationals. A numerical
feasibility report alone is never accepted.

To discover the columns, start with the signed coordinate vectors
scaled to unit W mass on the positive axes. Close under the projections
$\mathrm{Id}+P,\mathrm{Id}+Q,\mathrm{Id}+H$. Test the two base
fields at unit first-order rates and $L=0,1$ for tangency at each
vertex. Adjoin Euler steps from offending vertices, closing again under
the projections. Two rounds with steps $1/2$ and $2/5$ produced this
ball after scaling by 60. Only the listed columns and exact checks
are used in the proof.

## From nonincrease to convergence

Let $\|\cdot\|_K$ be the gauge of K. At a unit vector x, every
supporting functional $\ell$ with $\ell(x)=1$ has $\ell(Gx)\le0$
for every tested generator. Thus the upper right derivative of the
norm along the error dynamics is at most $-m\|x\|_K$ by homogeneity
and the maximum of the active facet functionals. This proves the
exponential estimate at positive dilution. All points of an omega
set lie on complete bounded trajectories on the prescribed class,
so the estimate applied from the past gives convergence also for
initial totals different from the prescribed totals.

At zero dilution above threshold take a maximum of the norm on the
compact interior omega set. Suppose it is positive. Divide the error
by its norm at that point and call the unit vector x. Along a complete
orbit through the point every active facet functional has derivative
zero, because its value attains a maximum there. Freeze the coefficients
at that instant and write
\[
             T=M+b r^{\rm abs}P+b p_*Q+k a^{\rm abs}H+(I-D)U .
\]
For sufficiently small $\epsilon>0$ the map $S=\mathrm{Id}+\epsilon T$
takes K into K by convex combination of the checked maps and the
identity. Suppose $T$ were injective. Choose $w$ with $Tw=x$ by finite
dimensionality. Hahn--Banach supplies a linear functional $f$ dominated
by the gauge with $f(x)=1$. Every such functional has $f(Tx)=0$ by
differentiating along the complete orbit at its maximum. Consequently
$f\circ S$ has the same properties. Iterating gives
\[
 (f\circ S^n)(w)=f(w)+n\epsilon\le\|w\|_K,
\]
a contradiction. Thus a positive maximum requires a nonzero vector in
$\ker T$. This argument only needs a convex ball and a two-sided orbit.

But $WT$ as a row functional acts by $k a^{\rm abs}y/2$, since
$L=1$. Interiority forces $y=0$ on the kernel. The h, $a+h$, t
and $y+h$ balances then give
\[
 h=a/(2O),\qquad z=a/B,\qquad t=a/(2D),\qquad c=a/(2J).
\]
Consequently $r=-h-c$ and $p=-a-z-t-h-c$ have sign opposite to a
if a is nonzero, contradicting
$b r^{\rm abs}p+b p_*r=(I+J)c$. Thus the kernel is zero. This rules
out a positive maximum and finishes the proof.

The construction explicitly uses the direction of the nonlinear
secant gains. Arbitrary switching in this family is controlled in the
common norm, but [33](33_switching.md) shows that extending the same
argument to unrestricted rates would require additional information.

## Lean verification

After building the library with `lake build LeanTheory`, run
[`lean/check_polytope.sh`](lean/check_polytope.sh). The script compiles
the following modules from source in a fresh directory and checks the
axiom reports for the three dynamical conclusions.

* [Ball](lean/PolytopeBall.lean) and [Weights](lean/PolytopeWeights.lean)
  verify 1,152 integer convex combinations in the kernel. The numerical
  search software is unnecessary for replay.
* [Rates](lean/PolytopeRates.lean) interpolates over the entire parameter
  region. [Secant](lean/PolytopeSecant.lean) establishes the equilibrium
  capture bound and the exact nonlinear difference equation.
* [Gauge](lean/PolytopeGauge.lean) proves nonincrease from right slopes
  without requiring differentiability of the norm.
* [Global](lean/PolytopeGlobal.lean) proves `decay` on the prescribed
  class for all nonnegative growth rates. For positive growth,
  `paired_global` proves convergence from arbitrary nonnegative starts,
  uniform attraction on compact sets and Lyapunov stability. The proof
  maximizes the gauge over a compact set of complete trajectories and
  applies the estimate one unit of time into the past.
* [Support](lean/PolytopeSupport.lean) formalizes the argument by
  iteration of supporting functionals. [Kernel](lean/PolytopeKernel.lean)
  proves injectivity even when the free OmpR coefficient vanishes.
  [Equilibrium](lean/PolytopeEquilibrium.lean) constructs the positive
  closed equilibrium above threshold by the intermediate value theorem.
  [Closed](lean/PolytopeClosed.lean) proves `closed_global`, including
  Lyapunov stability and uniform attraction on compact sets of admissible
  starts. At and below threshold the existing
  [critical_relaxation](../../../LeanTheory/Design/EnvZCritical.lean#L358)
  applies by `setpoint`.

[Polytope](lean/Polytope.lean) contains earlier independent algebraic
lemmas for the margin, drift and scalar kernel calculation.

# A direct route from area decay to exclusion of a basin boundary

This gives a direct exclusion lemma for [147](147_block_area.md).
It replaces the invariant measure on the transverse bundle
of [36](36_transverse.md) in the positive growth case.

## Verified ingredients

[exclude_basin](lean/AreaTube.lean) treats a compact reference set
$S$ and any continuous score $d(x,y)$ vanishing on the diagonal.
Let the tube of radius $r>0$ consist of points $y$ with
$d(x,y)\le r$ for some $x\in S$. Suppose the equilibrium lies
outside the tube. For a trajectory from the basin, at each contact
$d(x,y(t))=r$, suppose the trajectory stays in the tube for all
sufficiently small positive time increments. The witness $x$ may
change. Then $S$ is disjoint from the closure of the basin.
Compact projection gives closedness of the tube, continuous
induction propagates membership, and convergence would put the
equilibrium inside the tube.

[tube_step](lean/AreaInward.lean) proves this local inward test
for a score $\max(\gamma(f),|p|)$ at a contact. Here $\gamma$ is
the gauge of a compact convex neighbourhood of zero. It suffices
that at contact
\[
 f'=V(f)-a f+e,\qquad p'=-ap,\qquad \gamma(e)<ar
\]
where $a>0$ and $V$ admits a positive Euler step preserving the
body and is homogeneous. This test tolerates a nonlinear error.

## Verified application to the chemical flow

Use the six picked coordinates on a fixed-total class. Let $F$
be the reduced velocity at the reference point $x$, $A$ its
Jacobian including dilution, and $D=y-x$ in these coordinates.
Use
\[
 f=F\wedge D,\qquad p=F\cdot D,\qquad a=2m .
\]
On a compact invariant set without equilibria the score controls
$\|D\|$ uniformly by homogeneity and compactness of the unit
sphere. Write the velocity at $y$ as $F+AD+N$, with
$N=O(\|D\|^2)$ uniformly. Advance the reference solution at speed
$1+q$ and the other at speed one. At contact choose the constant
\[
 q=\frac{a p+(AF)\cdot D+F\cdot(AD+N)}
         {F\cdot F-(AF)\cdot D}.
\]
The denominator stays positive for small radius, so $q=O(r)$.
Direct differentiation gives $p'=-ap$ and
\[
 f'=AF\wedge D+F\wedge AD+q AF\wedge D+F\wedge N.
\]
The first two terms are the verified exterior action including
dilution. The last two have gauge $O(r^2)$, enough for the local
test. Only the reference orbit needs the peak bound.

[AreaScore](lean/AreaScore.lean) proves positivity on nonzero
displacements with both totals fixed. [AreaSpeed](lean/AreaSpeed.lean)
and [AreaUniform](lean/AreaUniform.lean) implement the error bound
by continuity. Write the full displacement as $\delta v$ for a unit
vector $v$ with zero totals. At contact $\delta$ is the radius divided
by the score of the direction. Divide the two measured quantities
and the velocity difference by $\delta$, held fixed during this
local step. The divided difference uses the exact secant matrix
and extends continuously to $\delta=0$. The adjusted speed is
$1+\delta Q$ with $Q$ continuous near zero. The divided error
vanishes at zero, so compactness of the product of the core and
the unit directions gives one radius for every contact.

[AreaContact](lean/AreaContact.lean) proves
`GlobalEnvZ.Area.basin_core`. For the seven unit rates,
$0\le J\le1/20$, $b,I\ge0$, $k,m>0$, under any of the tests in
[147](147_block_area.md) including the sharper supply test, any
compact set of complete trajectories on the prescribed totals
meeting the closure of the physical basin contains an equilibrium.
The basin here is defined on the fixed-total class.
Run `lean/check_area.sh` after `lake build LeanTheory`.

## Connectedness and complete trajectories

[Orbit.omega](lean/AreaOrbit.lean) constructs a core from a trajectory
starting in the basin closure. Finite-time continuous dependence
keeps the trajectory in the closure. If the equilibrium is unique,
the preceding theorem puts it in this omega set. Local attraction
then gives a relative neighbourhood of the starting point in the
basin. [full_basin](lean/AreaBasin.lean) applies connectedness to
the closures of the basin and its complement on the prescribed
class. Finally, a complete trajectory accumulates in backward time
at some point in that class. Starting sufficiently far in the past
near this point forces the trajectory into any stable neighbourhood
before time zero. This proves `global_attractor` under local
stability and the return condition.

## Global theorem

[AreaGlobal](lean/AreaGlobal.lean) supplies both hypotheses.
Local exponential stability follows from the 196 checked Hurwitz
blocks. Every nonnegative equilibrium on this class is positive
for positive growth, hence is the unique positive steady state.
The complete-trajectory reduction gives convergence from every
nonnegative initial state, uniform attraction on compact sets and
Lyapunov stability. The theorem `peak_exists_unique` applies for
positive $b,I,J,k,m,E,R$ with $J\le1/20$ at the seven unit
rates under any of the peak tests, including the sharper supply test.

From the repository root run
`python3 notes/reasoning/2026-12-19-growth-stability/computations/verify_blocks.py --jobs 1`
after building LeanTheory. Then run
`notes/reasoning/2026-12-19-global-convergence/lean/check_area.sh --global`.
The first step reuses checked blocks when available.

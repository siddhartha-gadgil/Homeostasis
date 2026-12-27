# A direct route from area decay to exclusion of a basin boundary

This is a proof plan for the last step of [147](147_block_area.md).
It would replace the invariant measure on the transverse bundle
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

## Remaining application to the chemical flow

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

To apply the exclusion lemma one still needs to formalize this
estimate and construct a nonempty compact core in the closure of
the basin, disjoint from equilibria, assuming failure. A candidate
is the omega set of a boundary trajectory on the fixed-total class.
Use local attraction, connectedness of that class and continuity
of the flow for the boundary argument. Finally lift convergence
on the class to arbitrary initial totals using uniform attraction
and the complete-trajectory reduction.

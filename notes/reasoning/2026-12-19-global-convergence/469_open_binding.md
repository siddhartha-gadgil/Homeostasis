# 469. Stability under independent kinetic perturbations throughout the ATP interval

**Theorem** ([open_binding](lean/NetSlowCoreBoundaryRepairGlobal.lean)).
There exists a single δ > 0 with the following property. Choose any C in
[1,4]. Let all rates be positive. Effective ATP binding may differ from
C by less than δ, and each of the eight other first-order rates may
differ from 1 by less than δ, independently. The association rates for
phosphotransfer and removal are arbitrary. Then for every pair of positive
protein totals and every positive dilution rate the positive equilibrium
is globally asymptotically stable from all nonnegative starts. The same
conclusion holds under zero dilution on the prescribed totals above the
actual output threshold R > Growth.Y k, excluding the absorbing corner.
At fixed parameters attraction is uniform on compact subsets of the
admissible starts.

[468](468_binding_free.md) assumed eight exact equalities. The conclusion
now persists when the kinetic constants vary independently. No smaller
tolerance is required as association speeds or protein amounts diverge
or as growth slows. At zero growth the threshold moves with the kinetics.
The theorem gives no numerical lower bound for δ, hence no claim that
a measured parameter set falls inside this region.

## Repairing a degenerate dissipation inequality

Use the nine transformations Tᵢ of the 15 area coordinates in 468.
Write J for the induced first-order generator and T = T₁. The bilinear
form Q at index zero is positive definite. Consider the nine measurements
Q(PTᵢx, PTᵢx) with the same invertible P applied after every transformation.
The binding reset identities survive because the transformations compose
within the family. At P = I and the central rates k₀ the ordinary
dissipation margins dominate the squared Euclidean length of x.
For index one the margin is

    D(x) = 130 [Q(Px,Px) − Q(PTx,PTx)] − 200 Q(PTx,PTJx).

Four [sum-of-squares bounds](lean/NetSlowCoreBoundaryRepairGap.lean)
give D(x) ≥ ‖x − x₁₃ e‖₂² at the centre. Here e has ones in positions
7, 9 and 13 (zero based) and zeros elsewhere. For arbitrary rates
Te = e and TJe = 0. Put B = 130(I − T) − 100 TJ. Then

    D(x + t e) = D(x) + 2t Q(Pe, PBx).

At the centre positivity for every real t forces Q(e,B₀x) = 0.
Define Lx = Bx + x₁₃ e. The [central map](lean/NetSlowCoreBoundaryRepairUnit.lean)
L₀ is invertible. Indeed L₀x = 0 implies x₁₃ = 0 by pairing with e.
Projecting B₀x = 0 with T gives TJ₀x = 0 and hence Tx = x. Now D(x) = 0
and the strengthened bound gives x = 0.

Take [P = L₀ L⁻¹](lean/NetSlowCoreBoundaryRepairTransport.lean) nearby.
It fixes e and satisfies PB = B₀. Therefore D is exactly invariant
under translation along e. Strict positivity persists by compactness
on the unit sphere intersected with x₁₃ = 0, and on the full sphere
for the ordinary indices. Homogeneity and translation recover the
required inequalities everywhere. The tie criterion of 468 applies.

Finally J ignores both association rates, so they can be set to one
when testing the margin. A [compactness argument](lean/NetSlowCoreBoundaryRepairOpen.lean)
over the closed ATP interval gives one uniform radius. This argument
does not assert a uniform convergence speed over the parameter family.

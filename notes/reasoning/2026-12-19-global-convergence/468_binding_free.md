# 468. Global stability for both binding rates and all totals across a fourfold range of ATP binding

**Theorem.** Assume the eight first-order constants other than effective
ATP binding all equal one. Let the effective ATP binding rate C range over [1,4].
Take arbitrary positive transfer and removal association constants b,K
and positive protein totals E,R. For every positive dilution m, the
positive equilibrium is globally asymptotically stable from every
nonnegative start. At zero dilution assume R > C/K and take the
prescribed totals, excluding the absorbing corner. In both cases attraction
is uniform on compact sets of admissible starts at fixed parameters.
See [binding_free](lean/NetSlowCoreBoundaryOrbitGlobal.lean).

In particular the bound KE ≤ 2 from [467](467_transfer_free.md)
is gone. Transfer and removal may both bind arbitrarily quickly, with
no restriction on their relative speeds. At fixed nucleotide conditions
C includes the ATP concentration. In this family the ratio of productive
ATP capture to ADP binding varies from 1/2 to 2. The theorem spans this
change of kinetic preference without imposing regulator excess or
requiring an equilibrium phosphorylation measurement. It includes the
equal-rate centre and gives an explicit interval beyond it. The other
eight first-order rates are still constrained to be equal. This is a
model result without a joint experimental calibration.

## Resolving a tie between area measurements

We strengthen the [finite maximum criterion](466_envelope.md).
Suppose the maximum is positive. Require every maximizing measurement
to have negative derivative, with one possible exception. The designated
exception must either have negative derivative or tie another maximizer.
This suffices for global stability.

Indeed, on the compact transverse bundle of a hypothetical failure, give
all ordinary measurements the same multiplier 1+ε, leaving the exceptional
one unchanged. For sufficiently small ε > 0, each ordinary measurement
still has negative derivative wherever it is now maximal. Otherwise take
a sequence with ε tending to zero, pass to a common index and a convergent
subsequence, and contradict strict decrease at the limiting maximizer.
If the exceptional measurement is now maximal, it strictly exceeded all
the others before rescaling, so it too decreases. Apply the original
criterion. See [compactness](lean/NetSlowCoreBoundaryTieCompact.lean),
[priority](lean/NetSlowCoreBoundaryTiePriority.lean),
[the maximum theorem](lean/NetSlowCoreBoundaryTieSafe.lean) and
[its application to both binding reactions](lean/NetSlowCoreBoundaryTieAll.lean).
The multiplier is chosen after fixing the candidate bundle.

## Nine measurements from one form

Use the fifteen minors x in [467](467_transfer_free.md), with
coordinates (a,t,d,y,h,p) on each tangent vector, d = p+c = p−r−y−h.
There are three choices for the transfer map, taking p to p, 0 or
d+y+h. Independently there are three choices for removal, taking
(a,y,h) to

    (a,y,h),    (0,y−a,h+a),    (a−y,0,h+y).

All other coordinates are unchanged. Number the nine maps in this
order, removal varying fastest, starting at zero. Let Tᵢ be their
actions on the minors. Composition with a binding map again gives
one of the nine maps. These are transformations of variations,
not assumptions about complete consumption of molecules in the system.

Write s=C−1, t=4−C. Use the [integer matrices](lean/NetSlowCoreBoundaryOrbitData.lean)
D₀,D₁,D₂ and the area measurements

    Qᵢ(x) = (Tᵢx)ᵀ (t²D₀ + 2tsD₁ + s²D₂) (Tᵢx).

Each [coefficient matrix](lean/NetSlowCoreBoundaryOrbitForms.lean)
dominates the identity, hence the identity measurement Q₀ is positive
on independent pairs. Along the line to any binding image the minors
are affine, giving convexity. The four [binding tests](lean/NetSlowCoreBoundaryOrbitBinding.lean)
therefore follow from closure under composition. They remove all
concentration-dependent terms of the Jacobian when testing active
measurements. Positive dilution only improves the estimate.

## Cubic interpolation and exact verification

Let Qᵢ' be the [directional derivative](lean/NetSlowCoreBoundaryOrbitRate.lean)
for the first-order part at zero dilution. With the nonnegative coefficients
M in the [checker](computations/verify_orbit_envelope.py), form

    −100 Qᵢ' + Σⱼ Mᵢⱼ (Qⱼ − Qᵢ).

The score is cubic in s,t after multiplying by 3 = s+t.
For each i its [four coefficients](lean/NetSlowCoreBoundaryOrbitBlend.lean)
in the order t³,t²s,ts²,s³ dominate the squared Euclidean norm of x,
except that for i=1 the bound is zero. The
[36 exact square decompositions](lean/NetSlowCoreBoundaryOrbitSign.lean)
imply the score is strictly positive on nonzero x for i ≠ 1 and
nonnegative for i=1. At a maximizer the sum is nonpositive.
For i=1 it is exactly 130(Q₀−Q₁), so strict decrease follows unless
Q₀ ties Q₁. This is precisely the situation covered by the priority
argument above.

Numerical optimization was used to discover the matrices. The Lean
proof checks all coefficients over the rationals and the full
connection to the original equations independently of Python.

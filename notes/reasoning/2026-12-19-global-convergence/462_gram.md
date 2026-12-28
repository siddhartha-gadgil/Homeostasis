# 462. Direction-dependent area contraction from nine Jacobians

The [matched-speed obstruction](461_matched_speed.md) applies even near
a stable steady state. We can get strict local area decrease by changing
the relative weights of directions in the space of perturbations.
There is also a sufficient global test involving only nine matrices.

## Area in a fixed metric

Let V be the kernel of the two protein totals, F the velocity on the
prescribed pool and J its Jacobian. Write q(v) = vᵀPv for a fixed form
positive on nonzero vectors of V, with polar form b. Set

    W(x,v) = q(F)q(v) − b(F,v)²,
    r(J,v) = (Jv)ᵀPv + vᵀP(Jv).

Only the symmetric part of P matters. At a moving point take v in V
of Euclidean length one perpendicular to F. Project v to
u = v − b(F,v)F/q(F). Then u is nonzero, b(F,u) = 0 and W = q(F)q(u).
Adding a multiple of F leaves W invariant. Along the field and its
variational equation the derivative at this point is

    r(J,F)q(u) + q(F)r(J,u).

Indeed both vectors evolve under J and the cross term in the projected
frame has zero derivative at orthogonality. Strict negativity for every
such plane throughout the moving pool implies global asymptotic stability
by the [area criterion](460_area_test.md), with its usual admissible starts
and parameter hypotheses. See
[area_rate](lean/NetSlowCoreBoundaryGramFlow.lean),
[frame](lean/NetSlowCoreBoundaryGramFrame.lean) and
[gram_safe](lean/NetSlowCoreBoundaryGramSafe.lean).

## A local guarantee at every positive steady state

For positive rates and nonnegative dilution, at any positive equilibrium
there is a P giving strict decrease for all moving states on the pool
whenever four concentrations are sufficiently close to their equilibrium
values. These are ADP-bound EnvZ, EnvZ-P, free unphosphorylated OmpR
and free OmpR-P. They determine the concentration dependence of J through
the two binding reactions. The remaining species need no separate bounds.
The tangent Lyapunov form at equilibrium gives strict negativity in each
direction, which persists for nearby matrices, including small parameter
changes. This establishes local compatibility even in the example of
[461](461_matched_speed.md). See
[local_reactants](lean/NetSlowCoreBoundaryGramPools.lean) and
[local_area](lean/NetSlowCoreBoundaryNinePlanes.lean).

## A sufficient global test

Use the same P at all nine pairs of vertices of the two triangles

    (x₀,x₃) in conv{(0,0),(E,0),(0,E)},
    (x₄,x₆) in conv{(0,0),(R,0),(0,R)}.

The protein budgets imply these bounds. The relaxation may include
unphysical states. For each vertex Jacobian require

    r(J,f)q(v) + q(f)r(J,v) < 0

for all nonzero f,v in V with b(f,v) = 0. For each pair the left side
is affine in the four concentrations, so the inequality extends to the
pool. See [region_convex](lean/NetSlowCoreBoundaryGramAffine.lean),
[nine_cover](lean/NetSlowCoreBoundaryGramTriangle.lean) and
[nine_planes](lean/NetSlowCoreBoundaryNinePlanes.lean).

Alternatively, for each matrix find a positive a and linear functional L
that may vary by vertex, satisfying for every nonzero w in V

    r(J,w) + a q(w) ≤ L(w)² < 2a q(w).

This gives two quadratic form comparisons per vertex and allows expansion
in one direction. Apply the strict bound to q(v)L(f)f + q(f)L(v)v
when nonzero. Orthogonality gives

    L(f)²q(v) + q(f)L(v)² < 2a q(f)q(v).

The zero case follows because both coefficients vanish. Substitution of
the first comparison gives the desired plane inequality. See
[bessel](lean/NetSlowCoreBoundaryGramBessel.lean) and
[nine_modes](lean/NetSlowCoreBoundaryGramRank.lean).

This is a conditional global theorem. The local construction does not
supply a common metric for the nine vertices.

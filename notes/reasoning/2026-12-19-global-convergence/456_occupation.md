# 456. A stationary probability from one-sided bounds

For a path a in a compact Hausdorff space X with its Borel sets,
there is a single probability measure such that every continuous real
observable g whose values along a are the derivative of a function
bounded above on future times has nonpositive integral.
See [Occupation.probability](lean/NetSlowCoreBoundaryOccupation.lean).

Indeed these observables form a convex cone containing zero.
A strictly positive observable has a positive minimum, hence any
primitive grows at least linearly. Separate the cone from the open
cone of strictly positive observables. Reversing the separating
functional's sign and normalizing on the constant one gives a positive
functional nonpositive on the first cone. Apply Riesz representation.

In particular, bounded primitives give zero integral and a lower bound
on a primitive gives nonnegative integral
([Occupation.signed](lean/NetSlowCoreBoundaryAverages.lean)).
For a continuous path, a continuous time shift T by r preserves
the measure on a compact metric space
([Occupation.preserve](lean/NetSlowCoreBoundaryPreserve.lean)).
Indeed the integral of g along the path from t to t+r is bounded
and has derivative g(T(a(t))) minus g(a(t)) for nonnegative t.

This supplies the measure step of [36](36_transverse.md) once the
projected perturbation from [455](455_escape.md) is normalized and its
logarithmic length derivative identified. The lemmas apply to the whole
compact space chosen for X. To ensure support on an orbit closure,
choose that closure as X.

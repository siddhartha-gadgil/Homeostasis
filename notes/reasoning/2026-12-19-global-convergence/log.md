2026-12-19. Reviewed the local proof and EnvZGrowth balances. Start with boundary, entropy and feedback analyses.

The undiluted weighted drift isolates the sole boundary equilibrium. Compactness
and a stable-complement estimate reduce the nearby invariant sets to graphs
over one real coordinate. Independent comparison proofs cover several other
regions. A quadratic form found numerically was converted to an exact common
matrix for the unit benchmark.

The all-rate proof stalled on possible interior recurrence. A joint linear
matrix test has an unstable vertex for some equilibria. Cubic Lyapunov
search with concentration-weighted quadratic forms succeeded on selected
examples. Exact dual functionals exclude even the two-factor version at
other parameters. A larger relaxation with additional squares of quadratics
had numerical conditioning issues and produced no certified conclusion.
No evidence from freely switching matrices was used as a dynamical example.

Final rerun of the four scripts listed in the obstruction report passed,
as did lake env lean on lean/Boundary.lean with standard axioms.

20 December. Reviewed the obstruction, the model and the reduction to invariant sets. A shifted integrator excludes further states from all compact interior invariant sets. Test whether such extra weights remove certificate obstructions.

The shifted weight and a log correction overcame the previous polynomial
obstruction for both test cases. Reaction coordinates yielded an explicit
slow exchange criterion. At unit rates and unit enzyme total, an estimate
on the past of the orbit combined with a finite family of exact quadratic
forms extends global convergence to every regulator total. The verifiers
for the log certificates and the unit theorem use rational arithmetic.

The high regulator limit admits three complementary tests using invariant
averaging. In the other extreme, large enzyme total, the limit with finite
synthesis leads to two bounds on the correlation of free and bound ADP
complex. Convexity and positivity of two cascaded filters force collapse.
This proves the large enzyme theorem uniformly over dilution rates.

The complementary transfer-side correlation estimate covers small k.
Small J or small bJ/(I+J) also gives convergence by projection to one
or two coordinates, with a planar divergence argument in the two-coordinate
regime. Both arguments are uniform in dilution. For arbitrary finite rates
the two correlation estimates have additional terms from occupancy of the
other complex. The sign of their combined contribution is unresolved.

The active-pool estimates and the four-stage derivative bound handle
weak exchange in a family where some equilibrium quantities diverge.
When free regulator and dephosphorylation complex can both be large,
tracking and a two-dimensional projection remove restrictions on their
relative growth. The periodic-orbit argument uses a negative average
trace and attraction of every hypothetical cycle, then connectedness.
The nonlinear filter step with PR handles finite regulator, and a
clipping estimate covers fast binding as r tends to zero. The same
argument works under growth for exchange bounded below.

For small exchange under growth, the reaction-coordinate proof needed
a different common column. The rate from 5 to 6 can vanish. The new
scalar variable in 25 absorbs the reverse exchange term, and splitting
the first two reactions into a positive linear cascade restores the
mixing estimate. For unbounded r, 26 uses the graph argument and an
averaged estimate on its lag to handle comparable growth and exchange
parameters. This yields the large-complex theorem for all admissible
dilutions and positive q,r with the remaining nine quantities in fixed
compact positive ranges. Symbolic checks of selected identities passed.

Unrestricted global convergence remains unresolved. The derivative
method supplies a fourth high-regulator test, and 22 gives a strict
linear frequency estimate at every positive closed equilibrium.
The nonlinear extension has stalled. One driven system violates
an intermediate transfer inequality, and a second construction
reverses the output-side sign when two fluxes are external. In the
second construction the Z equation must be solved explicitly, so
the exchange law cannot also be imposed by fiat. Neither construction
provides a counterexample for the autonomous equations. Searches for
periodic orbits with truncated Fourier series did not yield a validated
orbit. See 27 for the unresolved sign and the exact assumptions.

Reran the exact logarithmic, unit-rate and frequency certificate
checkers and the symbolic growth identities. The Lean scratch file
Filters.lean checks the reciprocal scalar bound and the four-stage
chain estimate, including the specific clipped square root, with
standard axioms. The LeanTheory audit passed for 10036 declarations.
The analytic arguments for convergence remain outside Lean.

Rechecked the exchange constraint in the driven example of 27.
The periodic response construction in 28 enforces exchange exactly
while still violating the proposed frequency upper bound. Only U is
externally supplied. The discrepancy U minus PR is strictly positive
at a specified phase, so this cannot settle the autonomous problem.
Even corrections quadratic in the small currents with bounded
coefficients cannot repair this argument. The obstruction to the
unrestricted result remains a missing finite-amplitude estimate
that uses the two binding laws together.

The simultaneous entropy identity in 29 incorporates both binding
laws. Two admissible initial points in the same class exclude all
nonzero nonnegative constant weights on the species relative entropies.
The required sign on invariant measures does not follow pointwise.
This leaves the same obstruction to arbitrary-rate global convergence.
20 December, resumed. Source study on chemical reaction networks, compound matrices, multiplier inequalities and invariant measures.
The variance estimate in 31 reduces convergence to scalar output convergence uniformly through zero dilution. Exact checks in 30 and 32 rule out two particular approaches. Both SymPy checks passed.

The switched secant proof failed even for one varying coefficient
(33, ball arithmetic). Keeping the binding equations gives a qualitative
convergence test on each of the eight species separately (34), then a
compactness argument gives uniform comparison of variances (35).

Applied the normalized variational approach of arXiv:2212.07565 and
the volume-growth formulation of arXiv:2510.14870 to the relative
basin boundary, obtaining a constrained invariant-measure test in 36.
The five scalar lemmas in lean/Observability.lean compiled, each
using only standard axioms. The project axiom audit also passed.

A dual diagonal stability search led to the two tangent directions
in 37. The exact rational checker verifies all eight row signs. A
singular disk average extends the obstruction to C¹ penalties with
individual local minima. No dynamical counterexample follows.

38 treats a different unbounded equilibrium pool from 26. Fixed
input transfer has an unrestricted covariance sign. The h estimate
uses kR/8 ≤ N+O+m+k a*. Supporting two scalar algebra lemmas were added
to lean/Observability.lean. Arbitrary-rate global convergence is open.

The extra comparison coordinate of 39 keeps both binding terms as
nonnegative edge weights. Two diameter estimates (40,41) give growth
thresholds requiring no bounds on totals or either association rate.
Maximum and tie lemmas in lean/Diameter.lean pass the axiom checks.

The unit-rate proof 42 covers both totals without bounds. Its secant
expansion changes in the high free-regulator region. Rational reconstruction
of polynomial quadratic forms required preserving the artificial boundary
kernel. The exact checker passed 163 semidefinite and 117 strict tests.
The additional ranks 106 and 72 in 43 are the maximal possible by a
structural count. This gives a uniform open rate neighbourhood after
checking 96 further strict signs. The four checks from 33,37,42,43,
the Lean files Diameter and Observability and the project axiom audit
were run successfully. The global theorem at arbitrary rates remains open.

44 and 45 treat simultaneous growth of both protein pools. Scaling by
the largest deviation before taking limits preserves even excursions
small compared with either total. The frequency checker verified the
three signs with 1484, 496 and 305 terms. This excludes divergent
abundance ratios. Comparable totals at slow growth lead to a remaining
piecewise linear problem.

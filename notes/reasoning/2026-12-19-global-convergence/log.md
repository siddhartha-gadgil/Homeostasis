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

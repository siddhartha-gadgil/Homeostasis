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

46–48. The previous turn completed the paper update. For the remaining
large-pool problem, constant offsets can be removed by projecting the
steady solution line onto one binding graph. The fourth frequency sign
uses the real-part separation supplied by the positive synthesis term.
A separate excursion estimate integrates the release cost of h during
a positive y episode. This gives explicit ratio cutoffs while leaving
the common size threshold existential. The small-relative-excursion
case now requires the cubic and ratio identities in 48. Both the
FourthRow Lean file and the repository axiom audit passed.

Next investigate simultaneous switching of both limiting graphs.
When the cubic and ratio both hold, the centred binding graphs can
remain curved at the scale of the deviations. A proof just on the
piecewise linear system at the total scale would leave this gap.

49–50. The previous turn established the fourth oscillation bound.
For the double transition the frozen quartic is strictly stable for
all constant slopes, with a sharp bound given by one corner. Both
endpoint calculations passed with 46,085 terms each. Curvature of the
binding graph then gives a square-root lower bound on M. At a test
point where external switching is unstable, two graph primitives give
strict dissipation for all actual limiting graphs. The integer minors
and ball arithmetic trace passed. The new files remain research notes.

Next investigate loss of the primitive inequality as A and O increase
along the family A=O=n, C=D=F=J=1, B=1/(6(n+1)). The common quadratic
test already fails at n=50 by the switched example. Preliminary
optimization of the static primitive inequality loses feasibility
between 50 and 100. This last observation is numerical only.

51–54. The previous turn verified a frozen bound and a static example.
Including c as an energy coordinate gives a damped oscillator estimate
uniform in the family beyond n=50. The first draft missed the Oa term
in the r+c balance. Restoring it and keeping Oa as an independent
quadratic variable gives 200 strict matrix tests, all passed with
a margin of 1/500 on the symmetrized matrices. The two lag equations
and energy correction were checked symbolically. Keeping the full
quadratic form proves convergence under three explicit rate conditions
for all totals and both arbitrary association rates, with 528 verified
dissipation matrices. At a different positive equilibrium, the retained
part of the projected Jacobian has a positive eigenvalue. A separate
direct certificate proves global convergence there. The outward
example and direct certificate also passed exact verification.

For further work, mixed lag terms are necessary for smooth projected
energies with positive slow Hessian at the example in 54. Try controlling
their large kinetic coefficients by using the exact dependence of each
coefficient on both the projected difference and its lag, or combine
a projection for one pair with the direct secant for the other.

55–59. The preceding turn established the limitations of constant-product
projection. Using the actual complex nullclines gives three stable
reduced Jacobians by exact polynomial tests. Partial projection also
gives a full kinetic certificate including the outward example.
The limiting argument at fixed association-to-release ratios uses
uniform tracking of differences to include zero inverse speeds in
the closedness theorem. All three reductions and the 108 energy
inequalities of 56 passed their checkers.

The new common polyhedral norm uses both binding rates as arbitrary
nonnegative gains. Starting from signed scaled axes and closing
under binding projections, two extensions at failed tangent tests
sufficed to find a 64-vertex certificate. All 1,152 rational cone tests
passed with weight sum at most 25/2. Positive dilution gives exponential
decay on the class. At zero dilution a proper invariant face would
force a nonzero kernel. Moving the mass face gives an open extension:
90 interior and 38 relative-interior tests passed, including the
coordinate subspace checks. This extends the unit-rate result to
unrelated association rates and all totals and growth simultaneously.

The unrestricted question remains open. The external switching
obstruction 33 prevents simple extension of the same gain argument
to all rates. A useful next attack is to retain the dependence of
both variable gains on the state in the polyhedral test. For explicit
bounds in 59, test perturbed Euler images on the mass cone, and
control the radial movement of the remaining vertices by strict slack.

The three lemmas in lean/Polytope.lean and the repository axiom
audit passed. The polytope theorem as a whole is not formalized.

## 60. Explicit tolerance at equal first-order rates

Enlarging the vertex list and closing under all six binding maps
allowed a moving mass face even at the equal-rate point. All 168
distinct endpoint tests passed with rational reconstruction at
radius 1/10000. This removes the association ratio restriction of 43.
The unrestricted global question remains open.

## 61–62. Area contraction in moving coordinates

The search for common norms on the two-complex reduction again
showed numerical growth under external switching. Returning to the
Li–Muldowney area method, use slopes solving time-dependent
variational equations instead of differentiating algebraic roots.
This permits arbitrary transfer association in 61. The 35 signed
vertex tests and the zero product passed. A separate cumulative
coordinate system handles both arbitrary associations in 62.
Weighting the two columns separately and estimating the integrated
trace loss removes all compactness conditions from the sufficient
inequality. The SymPy Jacobian and moving graph checks passed.

The unrestricted case remains open. The rate condition in 62 comes
from treating four directions as fast, and 61 retains a third slow
direction. A further approach is to treat the two binding gains
through their exact time-dependent slopes while keeping more slow
directions, testing area decay on the resulting blocks.

## 63. Backward paths of area elements

For the four-dimensional limit retaining c and h, numerical products
of switched area matrices showed strong amplification for slow J.
This led to distinguishing the stale transfer row from the two
nucleotide rows. A voter-model graphical construction represents the
full tangent area by Poisson updates. Trace two histories backwards
to estimate the chance they retain different earlier values.
Charging persistent stored g values to the frequency of rank loss
uses an occupation estimate in both time directions. This treats
arbitrary binding gains without assuming that N is fast. The
second version uses O then F instead of a uniform lower bound on N.
All thirteen rank-one updates, the area identity, spanning test,
finite configuration cases and filter identities passed in SymPy.
The probability proof is analytical.

The general question remains open. A further direction is to
control the s row over long intervals by the actual coupled
birth and death rates of free p and r, since its lifetime need
not be short when I is small. The switching example is external.

## 64. Clearing transfer history by concentration turnover

The copying proof needs the transfer row to lose its initial value
on short windows. Products of external schedules can amplify area
when this fails. For autonomous trajectories bounded exposure to
both free transfer partners on a fixed window forces both partners
small and hence bounds ATP-bound enzyme and bound output in integral.
Two nested cutoffs avoid the endpoint error when the ATP fraction
is small. The resulting alternative is large I plus the isolated
ATP fraction times bE, with no lower bound on I individually.
A separate area norm gives the elementary condition 2m ≥ J+O.

## 65. Smaller catalytic steps

Taking half-steps at twice the frequency gave a common norm with
cost 5/4 for the two catalytic events. The 2,071-row certificate
passed verification including 7,510 distinct rational reconstructions.
This halves the elementary bound of 64. A search at a still lower
growth factor did not yield a certificate. The unrestricted question
remains open. To get beyond arbitrary switches, explore the turnover
bounds of 64 for both complexes together.

## 66. A frequency sign with both inputs present

External area switching still showed growth numerically after the
two rapid binding steps were made static. Instead of allowing arbitrary
slopes, retain both graph primitive identities simultaneously. The
enzyme capacity sum gives the relative coefficient needed to cancel
the leading imaginary cross term. The determinant test passed with
19,950 positive coefficients including endpoint checks. The theorem
uses no ratio assumptions on the strong associations or the totals.
It treats m tending to zero, so the 44–49 large-pool restrictions
can be bypassed in this region.

The unrestricted question remains open. A further direction is to
estimate the defect of these two primitives at finite binding
speeds, using the actual complex derivatives. Another is to vary
the remaining derivative multipliers P'R' and A'Y' to widen the
positive determinant region.

## 67. Retaining finite output binding

A weight controlled by the actual complex release equation allows
the [shifted frequency test](67_weighted.md) even when the impulse
response changes sign. The chain estimate of 20 lowers the required
coefficient to 3/4. The exact checker verifies the cubic stability
conditions and three frequency coefficients, including the endpoint,
and a case outside the earlier tests in 09, 10, 11 and 23.
The limit still needs both R and bR large. At bounded bR the free
phosphorylated sensor contributes another dynamic variable.

## 68–69. Keeping free phosphorylated sensor

The [four-stage estimate](68_four_shift.md) replaces the cubic of
67 by a quartic when bR has a positive finite limit. Ordering two
pairs of time constants makes all coefficients of the shifted
frequency test positive after expansion. The original storage
term can have a negative frequency contribution. Two bounds in
terms of the transfer current absorb it under the displayed test.

The opposite endpoint bR tending to zero at fixed E and large R
is covered by [69](69_slow_area.md). More generally slow transfer
catalysis now works for all regulator totals, with only an upper
bound on kE and compact positive ranges for the seven remaining
first-order rates. A first record of one weighted area coordinate
implies that the accumulated transfer damping on each recent
fixed interval is small. The remaining tangent coordinates then
give a signed contribution by a frozen linear response. SymPy
verified all fifteen area equations and that response identity.

The unrestricted case remains open. The record argument relies on
small J and small free ADP-bound concentration in scaled units.
For general J the term from transfer into the free sensor equation
need no longer be small. A possible extension is to include that
flow in the transient generator and use its mass balance to control
the area driven by the release events.

## 70–71. Small abundance of either protein

The [frozen copying lemma](70_frozen_copy.md) establishes exponential
area decay with the output-side binding derivatives frozen at zero
free sensor and any output from zero to the closed set point. It is
uniform over the other two binding derivatives and all transfer
dissociation rates, with only a lower bound on J. The change of
coordinates degenerates at the closed set point, where a quotient
and one constant input take its place. Bounded changes on finite
intervals and the small-J case of 69 then give the small-kE theorem.

For [small kR](71_small_pools.md) with kE bounded below, subtracting
the output pool from the free-sensor equation cancels the potentially
unbounded return flux. The two complex filters together use at most
half the derivative norm in the scalar feedback estimate. This
completes a uniform neighbourhood of both axes. The lift and both
product identities were checked in SymPy. A finite enumeration of
the two coupled copying schedules checked 11 terminal configurations
for each core size.

The general problem remains open. In extending 12 to arbitrary
transfer kinetics, two stages can separate release of regulator
from return to the output pool. Then the total amount outside
the output pool and the transfer flux are no longer proportional.
The one-stage tangent inequality in 12 does not immediately apply.

## 72–73. Large sensor and a two-stage return

The cancellation of Jc from 71 and scalar complex filters bound
the flux even for unbounded transfer kinetics. At small effective
transfer with simultaneous slow synthesis the area argument of
69 works with a modified exponential weight. At fast transfer both
the pool and its variation can be eliminated. The remaining limit
requires finite positive bE and J, bounded I and bounded mkE.
The positive equilibrium is Hurwitz by a scalar resolvent calculation.
See [72](72_transfer_limits.md) for the reduction including boundary
cases and the exclusion of collapsing fluctuations.

In the finite limit, the [derivative multiplier](73_return_phase.md)
has a strict frequency sign at every positive frequency. It imposes
a lower bound on a weighted growth rate of free ADP-bound sensor.
A separate exact sign check covers six equal first-order rates
and return time at most 15 in their time units, including closed
classes. The SymPy scripts verified the algebra and 234 coefficient
polynomials, ten requiring root counts.

The missing step is controlling the time-varying factor U in the
law X = -UQ/y_b. A static sign on X paired with Q would suffice
but can fail at intermediate frequencies. One remaining direction
is to bound the weighted slope in (3) of 73 by using the actual
production of U and the phase of the returning flux.

## 74–75. Large regulator totals with still larger sensor totals

The projection on the output binding law supplies the derivative
term in [74](74_output_graph.md). Its multiplier uses the ADP
release rate. After clearing denominators the sign for finite
return speed needs six AM–GM pairings. Infinite and zero effective
return speeds have separate nonnegative expansions. At vanishing
return speed the absolute return flux may still have a positive
limit. A logarithmic estimate there compares free output y with
the concentration it would have at fixed bound output. This
leaves any failure with E/R diverging in the finite two-stage
limit of 72, even with no transfer-rate bounds.

For [75](75_return_sector.md), at a maximum of H the two positive
convolutions give U at most H, so free output is at least its
equilibrium value. The resulting bound on U improves the static
frequency inequality by a squared term. The new test includes
the exact sign reversal at the end of 73 when the limiting return
flux is one. The general two-stage case and global convergence at
arbitrary abundances remain open. One direction is to extend the
derivative pairing of 74 to finite output binding, where the two
free reactants no longer lie on a static decreasing graph.

## 76. Pairing the output with the derivative of the binding flux

The product rule turns the derivative pairing of V with Y into
half the pairing of the derivative of U with squared Y. The first
has a strict linear frequency sign. The second can use the cubic
convexity gap, which lies between one and two times a squared
difference of powers, up to a common factor. This allows an
explicit negative part of the kernel. A rational exponential
majorant works across seven return-time intervals including
the sign reversal of 73. The [exact calculation](76_cubic.md)
uses positive convolution factors after a finite recurrence.
For much larger return times the negative part can exceed the
frequency margin in exploratory numerics. The power of Y in
the product rule is adjustable, so both pairings could share
the nonlinear cost. The full two-stage problem remains open.

## 77. Sharing the nonlinear cost

The product rule permits the exponent one third on the V side.
The corresponding sensor kernel may then have three times the
negative envelope. The two endpoint filters in the release ratio
give elementary estimates on the V side. The [result](77_powers.md)
covers comparable stage speeds through return time 60. All ten
rectangles passed exact checks. For still slower returns the
separate kernel bounds lose information about the common signal.
A possible next step is to exploit positivity of the intermediate
complex concentrations to restrict that signal.

## 78. Slow transfer with both totals unrestricted

The earlier slow-transfer argument lost uniformity through its
estimate of absolute catalytic input. In the [new proof](78_uniform_transfer.md)
the transfer *deviation* has small gain independently of totals.
When the supply at equilibrium stays positive the normalized
limit therefore has constant input. A storage formula on the
output side balances the dissipative sensor response, with a
piecewise linear primitive in the large-supply limit.

For vanishing supply the scaling of the c variation balances
the catalytic and binding couplings. The damping L can be much
smaller than the supply, but the free sensor has a strictly
positive response per unit supply, enough to exclude a record
of the weighted area. SymPy verified the output formula, its
linear limit, the sensor identities and all fifteen rescaled
area equations. The smallness threshold remains qualitative.

Any sequence of failures with the seven other first-order rates
in compact positive ranges now needs J and b(E+R)J/(I+J) bounded
away from zero, independently of all abundance scales. The next
opposite regime is rapid catalytic release, where the transfer
complex may have small concentration but its flux need not have
small variations.

## 79–80. Rapid transfer in regulator excess

The two rates J and bRJ/(I+J) must both diverge to remove the
transfer pair by this argument. A lower bound on free regulator
comes from the shifted weight. The flux deviation stays bounded
in normalized norm and its replacement by the upstream catalytic
flux is valid against tests with bounded derivatives.

In [79](79_rapid_transfer.md) the remaining two filters have
interlacing poles and zeros. This strengthens the reciprocal
estimate sufficiently to overlap with the derivative estimate
of 23. The common parameter inequality reduces to a quadratic
with a discriminant checked by exact root counting.

In [80](80_rapid_growth.md) positive dilution introduces a zero
at frequency zero in the derivative pairing. The undifferentiated
balance fixes the sign of slow output deviations and excludes
concentration of spectral mass there. The extra term in the
reciprocal estimate has a nonnegative average. This removes
the small-growth hypothesis at the same abundance separation.
The proofs are analytical with auxiliary polynomial checks.

The main remaining issue in extending this rapid-transfer
argument is depletion of free regulator. Instantaneous transfer
can then leave free phosphorylated sensor, and the limiting
response may switch between two branches. Also, a finite transfer
time retains extra filters that need separate estimates.

## 81–82. Allowing depletion on either side of transfer

The two static graphs can switch branches. One possible frequency
approach is to weight delayed differences on each graph, related to
[Zames–Falb multipliers](https://arxiv.org/abs/1704.02484).
Instead the [new proof](81_switch_barrier.md) uses the physical
concentrations before normalization. In the limit of rapid
transfer the active output velocity switches downwards at each
transverse crossing. Differential inequalities on the two faces
exclude positive velocity on bounded complete trajectories.
The residual normalized problem has a fixed output and the first
frequency test of 44 applies at zero transfer residence time.
A weighted two-variable projection handles diverging release
and dissociation rates simultaneously.

With [finite residence time](82_residence.md) a single continuous
quantity controls output velocity on both faces. The condition
JF at most BD pays for the upstream input from the ATP-bound
state. Both arguments work for arbitrary ratios of the totals.
SymPy checked the barriers, the projection loss, and the 328-term
specialized frequency test. The three original frequency checks
of 44 also passed. The rate restrictions are sufficient only.
A further possibility is to bound the maximum of the current
flux excess and a linear extrapolation towards its input, to
cover more intermediate residence times.

## 83–86. Removing the fast transfer assumption

The [correlation estimate](83_correlation.md) uses the fact that
the first frequency sign of 44 survives division by the squared
modulus of the shifted derivative. The nonlinear transfer law
gives the opposite sign by a tangent inequality at the free
regulator level corresponding to stationary h. This works even
when the transfer complex retains a finite residence time.

The [velocity argument](84_output_only.md) first used fast
dissociation to control the net association flux. The subsequent
[release comparison](85_release.md) instead traces the interval
of increasing release before an offending maximum. A scalar
exponential inequality uniform in the residence time removes
all three transfer restrictions in a region of first-order rates.
For [positive growth](86_output_growth.md) the maximum output
enters the comparison through a constant term. A bound on the
difference between the output pool and free sensor pays for
replenishment of unphosphorylated regulator. The resulting theorem
is uniform over all positive b,I,J, all dilution rates and all
abundance ratios in the stated region for large k min(E,R).

The three new SymPy scripts and the original and zero-residence
frequency checks passed. One remaining issue is that the
correlation test requires vanishing free output deviations.
At finite output binding the regulator balance contains an
additional free output signal. A direct extension would need
to control its contribution to the tangent inequality.

## 87. Slow autophosphorylation

A fixed-time limiting argument gives constant binding derivatives
even when bR diverges. At most two slow directions survive. The
corrected pools isolate a negative area trace, with a separate
estimate for the coupling from free output. This proves convergence
for sufficiently small F with bounded bE,kE, without any lower
bound on the association rates or restriction on R and dilution.
The symbolic block check passed. The basin boundary argument of
36 supplies the topological step. Removing the bound on bE would
require controlling large transfer derivatives near depletion of
both free reactants.

## 88. Unbounded transfer derivatives

A first record among six determinants forces the four cross
entries to saturate together on every compact earlier interval.
The resulting shape fixes the sign of the phosphorylation
contribution at the record itself, even if the transfer
coefficients spike at the endpoint. This removes the bE bound
in 87. The proof is analytical. Unbounded kE would require a
replacement for the estimate that ky vanishes uniformly.

## 89. Local scaling by active sensor

Normalize each past interval by the active sensor amount at its
endpoint. The transfer complex has bounded integrated input on
that scale. Rigidity of the limiting past forces nucleotide
equilibration unless the output binding coefficients are already
small. A direct contraction of pair determinants when row 5 is
fast completes the argument without bounds on either association
rate, either total or dilution. The proof is analytical. The
unrestricted global question remains open for intermediate F.

## 90. Effective phosphorylation

Rescaling the ATP-bound tangent row keeps the forcing in the
core equations proportional to CF/(D+F). The exact active pool
bound and a uniform estimate for the two nucleotide rows permit
unbounded D+F. This yields a convergence test even along sequences
where every elementary ATP rate grows. The proof is analytical.

## 91. Mixing of two transfer rows

The active-scale proof can exclude even concentrated pulses by
looking for an earlier interval with small integrated transfer and
large available substrate pools. The area proof compares transfer
row survival with a two-state chain killed on exit. Near a record
only the fourth row and the recorded row need avoid exit, which
removes the separate upper and lower bounds on I and J. The proof
is analytical. If I+J also vanishes the two transfer rows may keep
distinct histories, and there can be a third slow direction.

## 92. Relative turnover

After scaling by the total exit rate I+J, both directions of
output exchange can grow arbitrarily fast. A common error barrier
and the occupation time of the output binding row give uniform
bounds in this regime. Thus a relative smallness condition replaces
the fixed residence bound of 91. The proof is analytical.

## 93. Last reset of the transfer row

At zero growth the shifted integrator bounds the reset input by
the amplitude of the active sensor deviation, up to a vanishing
error. A convex chord estimate for the exact two-row response
bounds the conditional mean after the last reset at every age.
This removes the comparison with transfer turnover at low
effective phosphorylation. The proof is analytical. At positive
growth the shifted integrator contains an additional term
proportional to the equilibrium output deficit times the
free sensor deviation.

## 94. Opposite signs for the same correlation

The shifted balance gives an exact product identity involving the
deviations in active sensor and output. It produces a positive
correlation even with positive dilution. A tangent in free
phosphorylated sensor gives the opposite sign after the transfer
complex is included. This resolves the three-dimensional reduced
system and allows all transfer rates at small effective phosphorylation
when dilution is at least a fixed fraction of that rate. The symbolic
identity check passed. The remaining joint limit has m/f tending
to zero through positive values with (I+J)/f bounded.

## 95. Slow catalytic release relative to phosphorylation

Fast nucleotide residuals split the area system into two groups
according to presence of the transfer row. Only a small coupling
from the release rate enters the group omitting that row. This
leaves only J/f in compact positive ranges at low f and arbitrary
positive growth. The large output binding argument works for all
bounded J/f. The proof is analytical.

## 96. Low effective phosphorylation with no transfer restrictions

Track tangent areas at a first record on the basin boundary.
Strong damping of the transfer row gives a negative sign directly.
Otherwise a limiting trajectory may retain a source even as dilution
goes to zero. Opposing correlations force this trajectory to be
constant, after treating a potentially unbounded regulator pool.
The remaining frozen area system has no nonzero bounded past
solution. SymPy verified the area, polynomial and correlation
identities. This proves low effective phosphorylation at all
transfer speeds, abundances and growth rates. General convergence
outside sufficient conditions remains open.

## 97. A separation obstruction

A period-map calculation with externally prescribed transfer complex
disproves the first attempted extension of the positive free-pair
correlation to all rates. The full response can have a negative real
product at a single frequency, while the four-dimensional limit with
dynamic output binding has a positive product at all frequencies.
Exact SymPy verification passed. A further direction is to recover
the positive sign in this limit at finite amplitude, or to use a
multiplier that also exploits the missing transfer equation.

## 98. Exchange on the output side

A maximum of the shifted integrator forces a relation between
the two slow pools, even for arbitrarily strong output binding.
The derivative correction cancels the nucleotide residence error
in a weighted sum of those pools. A sharper chord estimate in the
last-reset argument closes the bound even with a continuing input.
The proof is analytical. At positive growth the extremum condition
has a dilution term and no longer forces equality of U and H.

## 99. Area contraction through the adjugate

A planar adjugate preserves a hexagon. Its displacement relative to
the determinant gives strict contraction between transfer resets
in the limiting area dynamics. At diverging scaled output binding,
one-sided comparison with a truncated binding rate recovers the
pool estimate of 98. The argument is analytical. The remaining
rate restriction enters when checking the upper face for q₂.

## 100. Weighting by the shifted integrator

The expansion on the second hexagon face requires a growing
integrator. Its logarithmic weight controls every face, including
the determinant comparison, up to arbitrarily small exponential
growth. A strict finite-rate bound in the last-event calculation
absorbs this loss. The proof is analytical.

## 101. Mean binding tests at finite residence times

A single low frequency with a quadrature component in free output
satisfies all four averaged gain signs strictly. The shifted
integrator gives the fourth sign. The two mean laws can be restored
by an implicit constant correction. SymPy verified the signs and
shifted identity. The construction loses the instantaneous size
constraint on the gains.

## 102. A finite window obstruction to slow motion

The shifted integrator bounds output even with vanishing effective
association. A reversible nucleotide filter controls deviations
using only the modulus of the two catalytic fluxes. At a transfer
peak both reactants have the wrong sign if both fluxes are uniformly
slow. This analytical estimate remains uniform for fast nucleotide
exchange and arbitrary totals and binding rates in the closed model.

## 103. Flux excursion at all dilution rates

At small growth, m times the normalized pool deviation vanishes
by an extremum comparison. The pool itself can be large. Compare
the shifted weight at a maximum to the two free reactants, then
use the pool extrema as comparison points for a catalytic peak.
This restores the uniform motion conclusion at every growth rate.
The argument is analytical.

## 104. A sign test in mean absolute value

The long-return case admits a scalar impulse decomposition.
The free output sign extracts the full instantaneous damping.
The delayed component is bounded using the survival function of
a probability convolution and the variation of the return flux.
This closes the long-time gap left by 77. Exact polynomial tests
join the cube argument to the shorter static tests. All three
checkers passed.

## 105. Dissociation independent of growth in the six equal rate family

A sharpened long-return estimate reaches 24. For shorter returns the
cubic dissipation test works even with complex poles by retaining an
extra real exponential stage. Real poles can be parameterized directly
and the fast pole cancelled before the kernel test. Residue bounds
treat the unbounded complex pair. The exact certificate passed in
all regions. This does not remove the six equal rate assumption.

## 106. Half the combined nucleotide pool

Taking half the sum of free and ATP-bound sensor in the transfer
comparison lowers the loss rate. A synthesis correction makes this
work at all remaining dilution rates. The result for high association
times the smaller total combines with 105 to need only a large product
with sensor total. SymPy verified the comparison identities.

## 107. A uniform recycling bound in the OmpR-excess direction

The normalized linear transfer limit now includes the full sensor
cycle. Its response to the output complex has absolute kernel mass
at most one fifth. Pairing the free output sign with the instantaneous
part of its equation then controls all delayed terms even with dilution.
The short-residence inverse uses a shifted cubic, and the long-residence
estimate uses a small correction to a quadratic filter. Both sets of
polynomial checks passed.

### 108. Rapid transfer through a change of limiting reactant

The fast perturbation pair tracks a common fraction of the pool
difference. At simultaneous depletion its loss follows by comparison
with the actual transfer complex. The remaining four rows contract
area in a 44-vertex norm for arbitrary measurable fractions. The
exact convex checks passed. This gives global convergence without
a regulator reserve or a fast output binding condition near the
six equal rates, by the basin boundary argument of 36.

### 109. Neutral area at slow release

An independent binding pulse followed by a long constrained wait
amplifies a neutral area for some slow release rates. The limiting
determinant comes from the first moment of nucleotide recycling.
The schedule ignores the concentrations. This suggests retaining
the free sensor balance to restrict rapid drops of binding gain.

### 110. A bounded remaining problem near six equal rates

A second area norm covers elimination of the transfer complex
alone, with both free pools still present. All 2270 distinct
nonzero generator images passed rational checks. A corrected
initial condition handles the fast release burst. Together with
107 and 108 this bounds all dimensionless parameters of a
possible failure when N/F stays in a compact positive interval.

### 111. Slow growth without a restriction on transfer dissociation

Keeping the equilibrium free regulator in one term of the binding
difference permits two norms according to the size of that fixed
coefficient. All 1373 distinct nonzero images across the two checks
passed. The closed proof permits zero dissociation. The compactness
argument of 110 makes the small growth extension uniform in positive
dissociation, both association constants and both abundances.

### 112. Explicit growth and association tests

Two exact symmetric hulls control dilution above one eighth of
the common rate or a weighted sum of dissociation, binding and
growth. All 1740 distinct nonzero images across the tests passed.
A frozen-kernel argument includes the equality cases.

### 113. Allocation among sensor states

An invariant cone proves positivity of the recycling response for
a/q at least twice the circulating pool, including complex poles.
Combined with 23 and 67 this gives convergence for sufficiently
abundant OmpR and slow growth whenever the ADP-bound sensor holds
at least three eighths of the sensor outside the removal complex
in the limiting allocation. The symbolic checks passed.

### 114. Finite regulator capture and arbitrary residence ratios

A directed four-cycle bounds the variance dissipation of both the
forward and reversed chains. Conditional occupation times then give
a positive impulse response at small exchange flux, uniformly over
the four residence times. The complementary derivative multiplier
closes the allocation criterion. Exact checks use a square to
control a negative monomial and a surviving mass lower bound of
9/20 on each block.

### 115. Sharper allocation with finite capture

The quartic shift now uses the harmonic combination of the two
pool sizes in its exchange term. Reversing the killed chain bounds
the subtraction at all four states. Exact polynomial and interval
checks passed, including both endpoint margins. The sufficient
allocation outside the removal complex drops from 6/7 to 5/7.

### 116. Fast nucleotide exchange with overlapping exit-rate intervals

A fifteen-form norm on four-row areas handles both binding reactions
when neither catalytic rate exceeds the opposite total exit rate.
The integer test verifies 105 copies and 30 midpoint identities.
The proof uses a basin boundary and a constrained area limit at
divergent free-regulator binding. At large output association on
the active sensor scale an interval argument identifies the smaller
of the two available pools, allowing the reset estimate of 98.

### 117. One-sided rate comparison for fast nucleotide exchange

Three regions in the normalized phosphorylation and removal rates
cover the faster-transfer direction, including rapid catalytic
release from a slowly dissociating complex. The integer grid search
gave a 33-form certificate for the intervening triangle.
Rational checks of all 376 images passed. Only O≤I+J remains
of the interval comparison in 116.

### 118. Obstruction on the faster-removal side

An explicit reset and hold period gives a growing area when
J(I+J+O)>2(I+J)^2 under external switching. The physical free
reactant balances give quantitative bounds on retention after a
pulse, excluding the proposed schedule in the model itself.

### 119–120. One threshold across all transfer rates in the closed case

A cooperative two-flux bound on absolute concentrations and deviations
controls rapid transfer. A free-reactant product comparison and a
three-row area argument exhaust its large and bounded effective
derivatives. At slow transfer the two stable modes of the corrected
system give different bounds on the transfer input. All 17 rational
sign checks passed. This gives a common nucleotide-exchange threshold
for all J when the removal probability is at most one fifth.

### 121. Rapid transfer with synthesis and dilution

The net binding flux L stays bounded using the difference u−Z to
control the source term. A moving product comparison gives continuity
on the normalized deviation scale. In the area proof, subtracting a
time-dependent response to the pool difference leaves a contracting
two-row block. A bounded derivative correction makes the final planar
determinant decay even for asynchronous nucleotide and transfer rates.
Together with 117 this removes the upper bound on J at every growth
rate under I+J≥O.

### 122. No lower bound on transfer success

On pairs with the transfer row, a norm involving both differences
from U bounds the undamped growth rate by O times the reciprocal
golden ratio. At small J the forcing is small relative to damping,
even if both association derivatives diverge. Together with 121
this gives one exchange threshold under I+J≥O.

### 122 refinement. Optimizing the bound for the three variations

A continuum of supporting forms indexed by hold time lowers the
sufficient exit ratio from 0.618034 to just above 0.278465.
A hold and two copies attain this growth exponent in the auxiliary
switching limit. Sharpness for the physical circuit remains open.

### 123. Weak transfer and fast internal reactions

A path decomposition tracks normalized differences even when the
removal and both nucleotide edges equilibrate at unrelated speeds.
At positive active pool the diagonal energy survives the limit.
For a vanishing pool, ordered backward responses bound the integral
of the fast binding kernel in the area equations. This removes both
bounds on N and the upper bounds on nucleotide exchange from 78.
The symbolic identities and area checks passed.

### 124. Optimizing the age of the last input

The integral of the decaying transfer input admits a single explicit
maximizer after multiplication by the inverse slow exponential.
The resulting log inequality separates into two monotone terms.
Exact polynomial signs and rigorous ball enclosures passed on 6 and
28 boxes for the two choices of active input. This raises the closed
removal probability bound from one fifth to two thirds.

### 125. Uniform copying with fast internal clocks

Backward paths on the core meet at free EnvZ with uniformly
positive probability by reversibility and bounded mean hitting
times. A small error in the output law stays small in cumulative
variables even when K diverges. Pairing cumulative with physical
rows recovers every area without an upper bound on internal speeds.
The regulator axis follows by uniform derivative-kernel estimates.
The checks of the lift, correction and path identities passed.

### 126. High OmpR excess at arbitrary growth

A derivative multiplier survives synthesis because the derivative
of the occupied sensor pool subtracts a probability average of
the free pool even at positive growth. In the fast exchange limit,
all 108 additional growth terms in the frequency test have positive
coefficients. An exact sextic sign check gives the bound 78 on
the adjusted phosphorylation rate. The linear version rules out
collapse and makes the limiting equilibrium locally attracting.

### 127. Finite nucleotide exchange at high OmpR abundance

The return filter includes both nucleotide states and both transfer
stages. Ten coefficient expansions certify the sign for two rate
regions. At divergent output binding the limiting graph can lose
smoothness. A whole-line frequency estimate between near returns
to equilibrium excludes even an excursion asymptotic to zero.

### 128. An explicit abundance bound

The mean signs of 101 omit the upper and lower bounds on variable
binding coefficients. Keeping both intervals gives a two-input
gain test with a determinant assembled from the four corners.
An integer Bernstein check on nine independent first-order rates
gives convergence already at a finite abundance ratio of 26 when
kE is one. This is conditional on kinetic information.

### 129. A ball for arbitrary protein abundance

At low regulator abundance the lower bound on free r in 128 can
disappear. Returning to the equilibrium secant with the actual
free a in the variable coefficient keeps the closed conserved
row. A five-ray cone handles all reactions except output binding.
Four further directions accommodate redistribution of the sensor
after output binding. The two lifts of each direction give a
common norm, checked symbolically by inequalities alone.

### 130. Slow escape from the transfer complex

The upper c lift at a corner of 129 becomes restrictive when
I is small. A separate pure c direction can store the deficit.
Its evolution requires differences between two nucleotide
distributions. A simplex of each sign provides those differences
at cost 1+I/J. Enlarging the lower c lifts compensates for ATP
dissociation and allows fixed autophosphorylation as I decreases.

### 131. Testing the common face

At the closed set point a common norm has a supporting face
from the constrained integrator. Requiring nonexpansion also at
lower output forces a sign throughout that face. A pair of transfer
resets converts it to a positive response condition, which fails
for sufficiently small dissociation with other rates fixed.

### 132. A fixed transfer coefficient

The obstruction of 131 uses a period with both transfer coefficients
turned off. Keeping the equilibrium coefficient of the regulator
deviation supplies the missing decay on the lower lifts and the
pure c direction. The negative z contribution pays for the upper
lift. Both sensor excess and a closed class near threshold supply
examples with fixed phosphate supply.

### 133. Free regulator capture

Fixing the other transfer coefficient permits deeper lower lifts.
A correction on ATP-bound EnvZ absorbs phosphate production.
Together with 132 this removes the regulator abundance constraint
for sufficiently large bE.

### 134. A regulator reserve from the phosphate budget

Keeping the measured phosphorylated pool fixed makes sensor cost
strictly increasing in bound output. Limited flux also bounds the
combined use of regulator by transfer and phosphorylation.

### 135. Nucleotide-dependent costs

Opposite corrections to two simplex costs pay for the pure transfer
direction even when transfer dissociation is arbitrarily slow.
The lower lift now allows either side of the catalytic rate.

### 136. Fixed capture can still give switched expansion

A dominant complex pair makes the response change sign. A short
change in the output coefficient then raises the conserved projection.
Keep the equilibrium coefficient fixed in the next tests.

### 137. A fixed coefficient closes the capture gap

The exact middle norm also acts on the section imposed by arbitrarily
fast output binding. One interval of available sensor suffices on
normalized maximizing orbits. The resulting slow-growth theorem is
uniform over both totals and all remaining binding parameters.

### 138. An affine price for each direction

Adding two axes and permitting prices to rise or fall with the output
deficit makes endpoint decompositions interpolate over the full range.
The singular limit argument of 137 covers small growth under perturbation.

### 139. Eight equal rates without the growth cutoff

A shorter ATP-bound axis prevents delay in the transfer complex
from forcing a negative free sensor error on the supporting face.
Two fixed balls now cover all output coefficients and capture rates.

### 140. A fast catalytic step

Scaling the transfer complex moves the capture coefficient to one
when dissociation is strong. A box on the conserved face covers
rapid capture with little dissociation. The two tests overlap at J=2.

### 141. Four moving directions

Only the lower lift on the x=0 side of the exposed box must vary
with inverse turnover. Common endpoint representations in twelve
coordinates give the continuum. Compactness then gives a uniform
neighbourhood with no upper bound on catalytic transfer.

### 142. Unrestricted transfer at slow growth

A projected disturbance bound seeds a dual hull near zero delivery.
Three exact lists cover the missing closed square. Compactness removes
the restriction on J in 111 uniformly in the remaining free parameters.

### 143. A moving dual face

An affine family of rows through W absorbs the dilution-dependent
output term. A shifted reset splits the binding image between that
family and a fixed ball, covering capture and delivery down to 1/4.

### 144. Quarter-rate alternatives

Splitting at seven eighths of the set point allows a fixed primal
ball away from it and a moving dual face nearby. Scaling and
compactness give three alternative uniform sufficient conditions.

### 145. The low-output switching obstruction

A projected H flow creates a negative sensor tail, seen by a
positive output endpoint before the zero endpoint discharges the
transfer complex. A fixed norm covering both endpoints must fail
for sufficiently small positive J even without varying J.

### 146. Projecting the fixed rows

Bound the transfer complex independently on the fixed ball while
retaining its full coupling on the moving face. This gives a
numerical slow-delivery bound with an equilibrium output test.

### 147. A two-block Bendixson proof

Separate the mixed area involving the transfer complex from the
other ten coordinates. A seven-direction norm and a finite dual
area test give explicit gain bounds when the actual output stays
below twice the set point. Cumulative comparison bounds that peak.

### 148. Supply variation and an output peak test

The logarithmic derivative of supply lies between −J and 16J.
A backward sensor estimate contradicts a peak at twice the closed
set point for J at most 1/300, removing the abundance restrictions
in the area proof in this range.

### 149. Peak-dependent control

Bound the logarithmic rise of supply as a function of peak output.
A first moment in the backward estimate handles all positive growth
rates and raises the unrestricted cutoff to 1/50.

### 150. Output deficit and growth tests

Seven primal polytopes give global convergence for L at most 7/8, hence also growth at least 1/54 at the equal centre.

### 151. Uniform global convergence

Three moving-face certificates complete the proof for all transfer kinetics, growth and totals in a single neighbourhood of six normalized ratios.

### 152. Planar ordering

A complex pair in positions two and three excludes a proper invariant cone for the exterior square even in a convergent class.

### 153. Periodic response dichotomy

Global convergence gives entrainment uniformly in the forcing period. Failure implies two responses to arbitrarily weak sparse changes of the two binding rates.

### 154. Periodic threshold

Order complete trajectories by the positive neutral coordinate and compare logarithmic growth via a stable shape estimate.

### 155. Dynamic crossover

Uniform reduction to a periodic scalar equation gives a strict frequency law for the leading mean output deficit.

### 156. Adjoint at the last failure

Closing a nearly recurrent segment in the maximum and sum norms forces both a bounded normal variation and a bounded dual mode.

### 157. Uniformity in all intermediate rates

Use a moving transfer graph to bound discounted delivery, then clip the removal complex deviation and compare with a four-state Markov chain.

### 158. Effective phosphate supply

A signed maximum in the output reaction and two nucleotide filters eliminate both catalytic release rates from the growth bound.

### 159. Three relaxation modes

A symmetric resolvent gives two positive convolution operators and a growth bound independent of ADP release.

### 160. Nonlinear output correlation

An exact logarithmic identity gives the opposite sign to the transfer estimate under an occupancy test at every growth rate.

### 161. Two kinetic correlations

Pair each complex balance with its own deviation and eliminate all free sensor motions by one killed-chain resolvent.

### 162. Total phosphorylated regulator

Subtract the source response and compare two linear functionals to bound peaks without assuming convergence.

### 163. Competing growth and delivery

Track the transfer complex and driven sensor chain separately, then use scalar contraction through infinite slow time.

### 164. Common inputs

A corrected output difference and compactness of translated inputs prove attraction without any periodicity requirement.

### 165. A time-dependent weight

Averaging a delayed square against free output replaces its peak by the amount replenished during the delay.

### 166. Index of the period map

Interpolate association fluxes to move periodic solutions off the unit circle. Degree and transversality force a positive even number of remote responses.

### 167. Least action near the last failure

Minimize additive flux cost over free periods just above the last failure. The endpoint derivative gives normality and a uniform adjoint estimate.

### 168. Prescribed output association

A Metzler system for five transformed differences contracts and preserves order. Replay of a single flux closes remote trajectories and gives a one-column action test.

### 169. Repeated crossings

Order of the driven chain and mean flux balance force two-sided excursions on every sufficiently late window of a nonconverging trajectory.

### 170. One-input nondegeneracy

Prescribe h locally, differentiate the period matrix on short bumps and use a logarithmic coordinate to exclude a persistent unit multiplier.

### 171. A gain from complex to output

The positive system bounds the total output deviation by the bound output deviation. A diagonal resolvent estimate closes the return at a peak.

### 172. A shorter multiplier

One exponential stage bounds temporal Fisher information by its loss plus entropy dissipation. This frees the phase comparison from the physical removal branching probability.

### 173. Finite exchange

A sharper information estimate and exponential factorization of the exit distribution allow a shorter derivative test at finite exchange rates.

174. Cooperative comparison retains four successive reactions and two reverse steps. The sharp fourth-order onset gives a lower bound on response time independent of regulator abundance. Global convergence for arbitrary rates remains open.

175. The two sensor input proof uses a Poisson equation, a uniform resolvent bound from first passage on reversible trees and an invariant mean-square estimate. No asymptotic cutoff or near-equality assumption enters. General global convergence remains open.

176. Joint sensor input estimates and removal occupancy give alpha + 9m/(N+O) at most 6/5. Verified all twelve Bernstein coefficients exactly. Unrestricted convergence remains open.

177. At the opposite extreme of nucleotide competition from 176, a corrected scalar balance handles singular fast binding, while a normally attracting graph and Bendixson exclude weak binding failures. Uniformity requires bounded ranges of the other rates. General convergence remains open.

178. A stable foliation blocks recurrent crossings on one branch of the limiting equilibria. On the other the planar divergence estimate still applies. Arbitrary kinetics remain open.

179. Uniform propagation through an unbounded reaction row and projection at vanishing X remove the capture restriction at slow ADP exchange and the free r condition in 177. The unrestricted theorem remains open.

180. Completed rare ADP binding by excluding fast excursions and proving opposing derivative estimates with a truncated logarithm and exact frequency signs. The full positive parameter problem remains open.

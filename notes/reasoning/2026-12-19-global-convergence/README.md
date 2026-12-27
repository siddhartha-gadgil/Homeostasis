# Global convergence of the Fig. 2D EnvZ–OmpR system

## Lean verification on 27 December 2026

The unrestricted convergence problem remains open. Six sufficient
rate regimes have complete Lean proofs here. The first four allow arbitrary positive
totals and association rates. The theorems distinguish positive growth
from the closed system, where the threshold and stationary boundary
exception matter.

| Rate regime | Lean entry point |
| --- | --- |
| [Paired rates](58_polytope.md) and [independent intervals](60_box.md) | [PhysicalRates](lean/PhysicalRates.lean) |
| [Nine-ray construction](129_nine_rays.md) | [Nine.rate_order](lean/NineOrder.lean) |
| [Slow complex dissociation](130_transfer_success.md) | [Success.rate_order](lean/SuccessOrder.lean) |
| [Equilibrium association and dilution](132_chemical_coefficient.md) | [Chemical.all_growth](lean/ChemicalBound.lean) |
| [Free regulator capture](133_regulator_capture.md) | [Regulator.combined](lean/RegulatorCombined.lean) |

The slow-dissociation regime permits [transfer success arbitrarily close to one](lean/SuccessExamples.lean)
by varying nucleotide kinetics along with dissociation. The last two regimes allow
arbitrarily small positive dissociation at fixed remaining rates
and totals under additional abundance conditions.

After `lake build LeanTheory`, run `bash lean/check_box.sh --both`,
`bash lean/check_nine.sh --success` and `bash lean/check_chemical.sh`
from this directory. All three rebuild
the standalone modules and check the axiom reports.

**Status on 21 December 2026.** The [uniform theorem](151_output_cover.md)
covers every transfer rate, growth rate and positive pair of protein
totals in one neighbourhood of seven equal reference rates. The
unrestricted theorem remains open. The [spectral example](152_planar_spectrum.md)
limits a global two-dimensional ordering argument.

## Earlier results

The [polyhedral norm theorem](58_polytope.md) gives global convergence
for **all totals, all dilution rates and both association rates arbitrary**
when the nine first-order rates are equal, and on an explicit family
including unbounded transfer-complex dissociation. The
[deformation proof](59_open_polytope.md) gives a full-dimensional open
set of first-order rates near a specified unequal vector with the same
uniformity. The earlier [unit-rate theorem](42_unit_totals.md) covers **both totals arbitrary**
and every nonnegative dilution. The [open neighbourhood theorem](43_open_rates.md)
extends it to simultaneous perturbations of all eleven rates with a
common neighbourhood independent of totals and growth. The
[uniform large-complex theorem](26_uniform_growth.md) covers a
different regime of arbitrary exchange rates, with the compactness
hypotheses stated there. See [the open step](27_open_step.md) for the
driven examples and the [stronger exchange obstruction](28_exchange_obstruction.md).
None of them disproves autonomous convergence.
A [two-state entropy obstruction](29_entropy.md) uses both binding laws
and excludes a family of Lyapunov functions for the autonomous equations.

## Original investigation on 19 December 2026

N-008 and N-009. PROBLEM_SOLVING / AUTONOMOUS / WITH_LEAN.

**Partial result.** The [proofs](04_execution_trace.md) cover the original
unit-rate benchmark at every dilution, the near-threshold regime for all
rates, small and large enzyme regimes, fast dilution, and the undiluted
boundary classification. The [obstruction report](05_failure_report.md)
includes exact checks and the outstanding interior convergence problem.

## Resumed on 20 December 2026

> Prove global convergence; stop if you find a counterexample or if some mathematical obstruction cannot be overcome and progress on it has halted after thinking at least 3 hours.

The model and convergence statements are those of the
[problem description](01_problem_formalization.md).

### Results from the resumed proof

At this stage the unit-rate result covered **all positive regulator totals**, at
enzyme total one. See [the theorem and proof](08_unit_all.md) and its
[exact verifier](computations/verify_unit_all.py). The new part uses
36 positive definite matrices and 1104 vertex checks. Together with
the earlier proof it permits all nonnegative dilution rates.

* [Logarithmic certificates](06_logarithm.md) prove global convergence at
  both examples obstructing the earlier polynomial search, and in open
  neighborhoods. See the [exact verifier](computations/verify_log.py).
* [Slow transfer](14_transfer.md) covers a small catalytic rate or
  small effective association rate, allowing all three transfer rates
  to vary. [Slow free-output binding](13_slow_binding.md) gives a
  separate regime. Both tests are uniform in dilution.
* [Large enzyme totals](12_large_enzyme.md) give convergence uniformly
  over dilution, even along sequences with bounded synthesis and
  vanishing growth. The rates and regulator totals may vary in compact
  subsets of their positive domains.
* [Reaction coordinates](07_reaction_coordinates.md) give an explicit
  sufficient condition and cover sufficiently slow nucleotide exchange
  uniformly in dilution.
* For fixed rates and enzyme total, four alternative tests give convergence
  for all sufficiently high regulator totals and sufficiently small dilution.
  The [projection test](09_projection.md) includes all sufficiently large
  fixed enzyme totals. The [reciprocal test](10_reciprocal.md) covers
  sufficiently small dissociation rate N independently of enzyme abundance.
  The [positive filter test](11_kernel.md) uses the roots of a cubic and
  includes examples with unrestricted N. The [derivative test](23_derivative.md)
  includes every sufficiently large fixed N.

* A [four-stage estimate](15_four_stage.md), a [tracking argument](16_tracking.md)
  and a [periodic-orbit proof](17_periodic.md) give a [uniform slow-exchange
  theorem](18_exchange.md) for unbounded equilibrium amounts of free
  regulator and dephosphorylation complex in the closed system.
* The [two-pool inequality](19_two_large_pools.md) and
  [nonlinear filter proof](20_nonlinear_filter.md) then allow arbitrary
  exchange rates for large dephosphorylation complex. The
  [growth extension](21_growth_filter.md) covers positive dilution
  with exchange relative to current bounded below. See each statement
  for its exact equilibrium scaling.

* [Fast binding](24_small_regulator.md) removes the lower bound on
  free regulator, with the small-exchange and large-complex corner
  proved in [the bounded regulator argument](25_bounded_free.md).
  The [uniform growth theorem](26_uniform_growth.md) completes
  the large-complex regime **without any bounds on exchange or
  free regulator** and with every admissible dilution. Its compact
  ranges are for the nine equilibrium quantities a,z,t,p,c,y,d,i,n
  listed there. [Symbolic checks](computations/verify_growth_coordinates.py)
  cover several identities in the proof.
* The [frequency argument](22_frequency.md) gives a short independent
  local stability proof at zero dilution and an explicit obstruction
  to the direct nonlinear extension of one filter inequality.
  See [the exact checker](computations/verify_frequency.py).

These are mathematical proofs with external exact checks where indicated.
The [Lean filter file](lean/Filters.lean) verifies the
[reciprocal scalar inequality](lean/Filters.lean#L62) and the
[four-stage chain bound](lean/Filters.lean#L136). The full convergence
proofs have no Lean formalization. The [remaining obstruction](27_open_step.md)
concerns the exclusion of
compact invariant sets disjoint from equilibrium outside the proved regions.
See [N-008](../../cases/N-008-envz-ompr.md) and
[N-009](../../cases/N-009-dilution-bounds.md) for the model and dilution
formalizations.

### Reproducing the checks

From the repository root use Python with SymPy installed and assertions
enabled. The scripts check exact algebra and matrix certificates. They do
not check the arguments about limiting trajectories or invariant measures.

```bash
folder=notes/reasoning/2026-12-19-global-convergence
for script in "$folder"/computations/verify_*.py
do
    python3 "$script" || exit 1
done
lake env lean "$folder/lean/Boundary.lean"
lake env lean "$folder/lean/Filters.lean"
lake env lean scripts/check_axioms.lean
```

## Literature-guided resumption on 20 December 2026

> Prove global convergence; stop if you find a counterexample. If you find a mathematical obstruction search the literature for all relevant techniques including those from other areas that can be used by analogy, and incorporate these in further attacks. Use all your creativity. Stop only if you do not see any fruitful approach to continue after searching the literature at some stage.

N-008 and N-009. PROBLEM_SOLVING / AUTONOMOUS / WITH_LEAN.
Keep the scope of 01. The starting obstruction is exclusion of compact
interior recurrent dynamics, including finite-amplitude oscillations.

[Source review](02_literature_review.md) and further results on
[area contraction](30_area.md), [uniform output observability](31_output.md)
and [feedback through total phosphorylated regulator](32_port.md).
Scalar output convergence suffices. Arbitrary-rate convergence remains open.

[An unstable switching example](33_switching.md) motivates a return
to the actual binding laws. [Any one species](34_any_species.md)
settling forces convergence. [Uniform gap](35_gap.md) proves that
any failures persist under taking parameter limits inside the domain
and require a positive variance in every species on invariant measures
without equilibrium atoms, uniformly on compact parameter ranges.

[A transverse instability is necessary](36_transverse.md) at the
basin boundary of any failure. [Lean checks](lean/Observability.lean)
cover selected scalar inequalities in 31, 34 and 38.

[An ellipse obstruction](37_ellipse.md) excludes additive species
penalties with individual minima even locally for one example and
nearby parameters. [Large equilibrium free EnvZ](38_free_sensor.md)
gives global convergence under an explicit condition on the other
equilibrium amounts, uniformly over admissible growth rates.

[Reaction coordinates with a seventh node](39_comparison.md) give an
alternative condition in the large-free-sensor regime. Two finite
thresholds for growth are independent of both totals and both association
rates. The [first threshold](40_diameter.md) uses only B,C,O and has
[Lean checks for its maximum inequalities](lean/Diameter.lean).
The [second threshold](41_exchange_diameter.md) can be made independent
of the common scale of B,C.

The [new unit proof](42_unit_totals.md) uses a
[small integer certificate](computations/unit_totals.json) and
[exact rational verifier](computations/verify_unit_totals.py).
The [uniform perturbation proof](43_open_rates.md) requires in addition
[rank and sign checks](computations/verify_unit_open.py). Both verifiers
use only Python and SymPy with assertions enabled. The resulting
neighbourhood of equal rates has no explicit radius. Excluding interior
recurrence at arbitrary positive rates beyond the proven regimes
remains open.

For arbitrary rates in compact positive ranges, [two large pools](45_two_pools.md)
proves convergence when both totals are sufficiently large and their
ratio is sufficiently far from one, uniformly over dilution. The proof
uses [three frequency inequalities](44_fast_limits.md) with an
[exact polynomial check](computations/verify_large_limits.py).

The [constant offset argument](46_fluctuations.md) strengthens the
three frequency tests to oscillation bounds. The [explicit ratios](47_ratio.md)
give rate-dependent abundance cutoffs for the large-pool theorem.
The [fourth frequency test](48_fourth_row.md) adds ADP-bound EnvZ
with a [Lean sign check](lean/FourthRow.lean). Together they show
that failures with excursions small relative to the totals require
two simultaneous limiting balance identities.

The [sharp frozen-slope calculation](49_frozen.md) uses a
[quartic check](computations/verify_double.py) to exclude excursions
smaller than order square root of enzyme total. A
[static graph Lyapunov function](50_static.md) handles a neighbourhood
of unequal rates containing two double transitions. The
[integer and interval checks](computations/verify_static.py) also show
instability under arbitrary external switching there.

The [transfer-complex energy](51_lift.md) gives a rate family with
unbounded fast first-order constants. The [lag estimate](52_lag.md)
gives a finite test and allows both association constants to grow
independently. [Full kinetic certificates](53_all_abundances.md)
give explicit thresholds independent of both totals and both association
constants. A [local obstruction](54_outward.md) shows why simply
varying the energy weights cannot cover all positive rates even at a
globally convergent equilibrium. These four notes link to rational
checks using SymPy.

The [three nullcline reductions](55_nullclines.md) have Hurwitz
linearizations at all positive equilibria, with an
[exact polynomial check](computations/verify_qss.py). Using one of
these graphs as [exact coordinates](56_one_graph.md) overcomes the
specific obstruction in 54. [Fast exchange](57_fast_exchange.md)
proves that global convergence of any reduced system passes to
sufficiently fast finite exchange, including the threshold case.
The [polytope](58_polytope.md) and its
[open extension](59_open_polytope.md) use separate
[vertex](computations/verify_polytope.py) and
[relative-interior](computations/verify_polytope_open.py) checks.
SciPy suggests supports and SymPy verifies all signs and identities
over the rationals. Keep assertions enabled.

The [explicit neighbourhood](60_box.md) covers independent changes
of 0.01% relative to A, with unrestricted association rates. The
[rational checker](computations/verify_box.py) uses
[62 columns](computations/ball.txt) and the binding maps of 58–59.

The [three-dimensional area estimate](61_area.md) uses a ten-vertex
ball and a vanishing product of two maps. The [two-dimensional
estimate](62_fast_area.md) gives an explicit all-abundance condition
with both association constants unrestricted. Both estimates act
on variations of the full kinetic system. See the SymPy checks
for [61](computations/verify_slow_area.py) and
[62](computations/verify_fast_area.py).

[Copying rows of the tangent equation](63_copy.md) removes the
fast dephosphorylation release assumption of 62 when the other
three reversals are sufficiently fast and the catalytic rates
are comparable. It uses backward paths and coalescence in an
auxiliary random representation of the deterministic area equation.
The [exact checks](computations/verify_copy.py) cover the generator,
finite configurations and filter identities.

[Turnover estimates](64_turnover.md) give an elementary dilution
test using only J and O and allow fast transfer dissociation in 63
to be replaced by high enzyme abundance or strong transfer binding.
The time-window argument uses the original concentration equations.

The [catalytic bound](65_catalytic.md) sharpens the dilution test
to $4m\ge J+O$ for arbitrary remaining rates and totals. Run the
[area checker](computations/verify_catalytic.py) with the stored
[dual vectors](computations/catalytic.txt) to reproduce it.

The [joint frequency proof](66_joint.md) treats small dilution
including zero and independently strong association at arbitrary
total ratios. It combines two graph primitives so their first-order
frequency terms cancel. Run the [polynomial check](computations/verify_joint.py)
with python-flint and assertions enabled.

The [weighted frequency test](67_weighted.md) covers high regulator
abundance and small dilution with finite output binding. Run the
[shifted polynomial check](computations/verify_shift.py) with SymPy,
python-flint and assertions enabled.

The [quartic estimate](68_four_shift.md) admits finite positive
limiting transfer rate bR, retaining free phosphorylated sensor.
The [shift check](computations/verify_four_shift.py) uses python-flint.

The [slow transfer proof](69_slow_area.md) allows arbitrary regulator
abundance and arbitrarily small sensor totals, uniformly in dilution.
Run the [area equation check](computations/verify_slow_transfer.py)
with SymPy. Both checkers require enabled assertions.

The [frozen copying proof](70_frozen_copy.md) treats small kE
uniformly over all transfer kinetics and regulator totals. The
[small-pools theorem](71_small_pools.md) adds the other axis,
giving a single sufficient condition on $k\min(E,R)$ uniform in
dilution. The two [lift and copying checks](computations/verify_frozen_copy.py)
and [balance checks](computations/verify_small_pools.py) use SymPy
with assertions enabled.

For large sensor totals the [transfer reduction](72_transfer_limits.md)
bounds every remaining transfer scale except the lower end of I.
The [phase test](73_return_phase.md) gives two restrictions on
that remaining finite system, including a convergence interval
at zero dilution. Run the [transfer algebra](computations/verify_return.py)
and [interval certificate](computations/verify_return_box.py) with
SymPy and assertions enabled.

The [separated-pool result](74_output_graph.md) proves convergence
for large kR and large E/R with all three transfer rates and dilution
unrestricted. Its [polynomial test](computations/verify_output_graph.py)
uses python-flint. For the remaining finite two-stage limit the
[nonlinear bound](75_return_sector.md) sharpens 73 and covers its
sign-reversal example at specified abundances. Run the
[sector checks](computations/verify_return_sector.py) with SymPy
and assertions enabled.

The [cubic dissipation estimate](76_cubic.md) excludes the remaining
two-stage limit for six equal rates, return time 12 through 32 and
second time parameter at least 2, without an abundance bound. Run
the [signed kernel certificate](computations/verify_cubic.py) with
python-flint and SymPy and assertions enabled.

[Fractional powers](77_powers.md) extend the exclusion through
return time 60 for comparable stage speeds. The final three rows
of the [same checker](computations/verify_cubic.py) verify the
new sensor-side bounds.

[Uniform slow phosphotransfer](78_uniform_transfer.md) removes
the sensor bound in 69. Sufficiently slow catalytic transfer implies
global convergence for all protein totals, both binding rates,
transfer dissociation and dilution. The [symbolic checks](computations/verify_uniform_transfer.py)
use SymPy and the area equations from 69. Run with assertions enabled.

[Rapid phosphotransfer](79_rapid_transfer.md) in regulator excess
uses two complementary estimates covering all output dissociation
rates. The [positive-dilution extension](80_rapid_growth.md) gives
the result at every growth rate. The [overlap check](computations/verify_rapid_transfer.py)
and [diluted symbols](computations/verify_rapid_growth.py) use
SymPy with assertions enabled.

[Transfer with regulator depletion](81_switch_barrier.md) removes
the abundance ratio condition under explicit rate inequalities and
rapid binding of output. A [finite residence time](82_residence.md)
admits a related flux bound, uniform in transfer dissociation.
Run the [switching check](computations/verify_switch_barrier.py)
and [finite-residence check](computations/verify_residence.py)
with SymPy and assertions enabled.

The [correlation lemma](83_correlation.md) handles finite transfer
binding when free output vanishes in the limit. This gives
[fast output binding alone](84_output_only.md) for a rate region
with sufficiently fast transfer dissociation. A [release comparison](85_release.md)
allows all three transfer rates to vary freely at slow growth.
The [all-growth result](86_output_growth.md) retains that freedom
when O is at most B within the indicated rate region.
Run the [correlation](computations/verify_correlation.py),
[exponential response](computations/verify_release.py) and
[growth](computations/verify_output_growth.py) checks with SymPy
and assertions enabled.

[Slow autophosphorylation](87_slow_autophosphorylation.md) allows
every regulator abundance and dilution with bounded bE and kE
and the other eight first-order rates in compact positive ranges.
Run [the block check](computations/verify_autophosphorylation.py)
with SymPy and assertions enabled.

[The record argument](88_transfer_records.md) removes the bE
restriction for slow autophosphorylation. It uses the area of
pairs of cumulative flux variations and allows unbounded bR and bE.

[Local scaling by active sensor](89_active_scale.md) removes
both association bounds. For sufficiently slow autophosphorylation
only the other eight first-order rates need compact positive ranges.

[Effective phosphorylation](90_effective_phosphorylation.md)
allows all ATP rates to vary, including diverging rates, when
CF/(D+F) is sufficiently small, D+F is bounded below and C/(D+F)
is bounded above. Both association rates, totals and dilution
are unrestricted.

[Transfer mixing](91_transfer_mixing.md) extends low effective
phosphorylation to every transfer speed with I+J bounded below.
Either transfer release rate can approach zero and either or both
can diverge. The proof uses a backward chain on the two transfer
rows and a concentration estimate for the integrated flux.

[Relative turnover](92_relative_turnover.md) permits arbitrarily
long residence in the transfer complex provided that both f and
f/(I+J) are sufficiently small.

[Closed-system resets](93_closed_resets.md) remove the relative
condition at zero dilution. Only low effective phosphorylation
and the bounds on A,B,N,O,D+F,C/(D+F) are required.

[Two correlations](94_two_correlations.md) prove global convergence
in the three-dimensional joint slow limit and in the eight-species
system at low f with m/f bounded below, for all transfer rates.
Run [the check](computations/verify_two_correlations.py) with
SymPy and assertions enabled.

[Slow release relative to phosphorylation](95_slow_release.md)
uses a common area estimate when the effective phosphorylation
rate and the ratio of catalytic transfer to this rate are small.
There is no restriction on dissociation, association, totals or growth.

[Uniform low effective phosphorylation](96_uniform_phosphorylation.md)
closes the remaining gap of 95. It applies for all transfer rates,
association rates, totals and growth rates under the specified
bounds on the other first-order rates. Run the [algebra check](computations/verify_uniform_phosphorylation.py)
with SymPy and assertions enabled.

[Driven correlation](97_driven_correlation.md) gives an obstruction
to extending one sign in 94 before closing the circuit and a positive
linear sign for fast nucleotide exchange. Run [the check](computations/verify_driven_correlation.py)
with SymPy and assertions enabled.

[Fast exchange on the output side](98_fast_output_exchange.md)
permits both nucleotide exchanges and output dissociation to
become fast at independent speeds in the closed model. Transfer
dissociation and both association rates and totals are unrestricted.

[Fast exchange at all growth rates](99_exchange_area.md) adds
the condition that O does not exceed the limiting effective
phosphorylation rate. An adjugate estimate excludes the area
record on a basin boundary. Association rates and totals are free.

[Weighted area at fast exchange](100_weighted_exchange.md)
removes the comparison of catalytic rates from 99. This gives
the full parameter scope of 98 at every dilution rate.

[Four averaged binding inequalities](101_mean_sectors.md) admit
a periodic path at every closed positive equilibrium even with
both mean laws imposed. This is an obstruction for a relaxation.
Run the [algebra check](computations/verify_mean_sectors.py)
with assertions enabled.

[Uniform motion of the catalytic fluxes](102_flux_motion.md)
excludes simultaneous slow drift on recurrent sets independently
of binding rates, dissociation rates and abundances at zero growth.

[Uniform motion at every growth rate](103_growth_motion.md)
extends 102 without a bound on dilution. The proof compares
translated intervals near extrema of different pools.

[All return times with six equal rates](104_return_motion.md)
proves convergence for large sensor excess, at zero growth or
with output dissociation at least half the common rate. Run the
[exact checks](computations/verify_return_motion.py) with SymPy
and assertions enabled, along with the checks of 73 and 76.

[All growth and dissociation rates at large sensor excess](105_all_returns.md)
removes the growth restriction of 104 for the six equal rate family.
Run the [certificate](computations/verify_all_returns.py) with
SymPy, python-flint and assertions enabled.

[Sensor abundance times output association](106_sensor_binding.md)
gives a sufficient condition independent of total regulator and all
transfer rates near the six equal rates, with arbitrary positive
output dissociation in compact ranges. Run the [comparison checks](computations/verify_sensor_binding.py)
with SymPy and assertions enabled.

[OmpR excess across transfer speeds](107_regulator_excess.md)
proves convergence for large regulator-to-sensor ratio near the
six equal rates. No binding or dilution condition is imposed.
Use the [exact checks](computations/verify_regulator_excess.py)
with SymPy and assertions enabled.

[Rapid transfer by area contraction](108_rapid_area.md) removes
the reserve and output binding conditions near six equal rates.
Run the [norm checker](computations/verify_rapid_area.py) with
SciPy, SymPy and assertions enabled.

[Slow release and a reset](109_release_reset.md) gives an exact
obstruction to extending the area method by arbitrary binding
schedules even with six equal rates.

[Fast transfer complex kinetics](110_fast_complex.md) confines
possible failures near six equal rates to bounded parameters.
Run the [area check](computations/verify_fast_complex.py) with
python-flint, assertions enabled and the adjacent data file.

[Slow growth with unrestricted complex dissociation](111_slow_growth.md)
combines two closed secant norms with 110. Run the
[exact checker](computations/verify_slow_growth.py) with python-flint,
assertions enabled and the two adjacent slow_growth JSON files.

[Growth and transfer binding](112_growth_binding.md) gives the
one-eighth dilution bound and a second test using free phosphorylated
sensor at equilibrium. Run the [checker](computations/verify_growth_binding.py)
with python-flint and the adjacent binding JSON files.

[High regulator abundance by sensor allocation](113_reservoir.md)
uses a three-dimensional invariant cone to remove the cubic root
test in a slow exchange region, and combines two further tests.
Run the [algebra check](computations/verify_reservoir.py) with SymPy.

[Allocation with finite capture](114_finite_reservoir.md) retains
the free phosphorylated sensor using occupation estimates on a
four-state Markov chain. Run the [symbolic checks](computations/verify_finite_reservoir.py)
with SymPy and assertions enabled.

[Five-sevenths allocation](115_sharper_capture.md) strengthens the
finite capture theorem with a larger shift and a reversed-chain
estimate. Run [the checker](computations/verify_sharper_capture.py)
with python-flint and assertions enabled.

[Overlapping exit-rate intervals](116_overlap.md) keeps both binding
complexes dynamic at fast nucleotide exchange. Run the
[integer area check](computations/verify_overlap.py) with Python 3
and assertions enabled.

[Fast catalytic transfer](117_transfer_faster.md) drops one comparison
from 116 by three area norms. Run the [checker](computations/verify_transfer_faster.py)
with SciPy and assertions enabled, keeping the JSON certificate alongside it.

[Stored transfer perturbations](118_storage.md) exhibit an obstruction
to arbitrary switching in part of the remaining region and a time
constraint imposed by the actual binding reaction.

[Closed rapid transfer](119_rapid_closed.md) removes an upper bound
on catalytic transfer at rapid nucleotide exchange. The
[two relaxation rates](120_modal.md) give a common threshold down
to arbitrarily slow transfer for removal probability at most one
fifth. Run [the checker](computations/verify_modal.py) with SymPy
and assertions enabled.

[Rapid transfer with growth](121_rapid_growth.md) allows all dilution
rates. Actual free reactant balances force forgetting in a two-row
variation system. Only a planar determinant survives in the most
strongly coupled case.

[Slow transfer with rapid exit](122_slow_exit.md) removes the
remaining lower bound on J under the exit comparison, and relaxes
that comparison at small J via a supremum over linear forms.

[Uniform weak transfer](123_uniform_slow.md) removes the exit condition
at small J. It also allows a small effective capture bound instead,
with independently unbounded nucleotide and removal speeds. Run
[the checks](computations/verify_uniform_slow.py) with SymPy.

[Majority productive removal](124_sharp_age.md) allows a removal
probability up to two thirds at every transfer speed in the closed
exchange theorem. The [checker](computations/verify_sharp_age.py)
uses SymPy and python-flint with assertions enabled.

[Uniform weak binding](125_uniform_axes.md) allows fast exchange,
fast dissociation and arbitrary transfer kinetics at small binding
on either protein scale. The [checker](computations/verify_uniform_axes.py)
uses SymPy.

[Abundant regulator with rapid exchange](126_abundant_phase.md)
allows every growth rate and independent transfer rates. The
[frequency check](computations/verify_abundant_phase.py) uses SymPy.

[Regulator excess with finite exchange](127_finite_abundance.md)
uses two rate tests at arbitrary dilution and transfer speeds.
The [checker](computations/verify_finite_abundance.py) uses SymPy.

[Quantitative regulator excess](128_abundance_box.md) gives
$kE\le1$, $kR\ge26$ for nine independent rates in $[1,5/4]$,
arbitrary b and every growth rate. Its
[integer checker](computations/verify_abundance_box.py) uses
SymPy and NumPy with assertions enabled.

[Nine rays](129_nine_rays.md) gives explicit first-order rate
comparisons with no restrictions on protein abundance, association
rates or growth. The polyhedral proof is by hand.

[Nearly certain transfer](130_transfer_success.md) allows the
closed transfer success probability to approach one. Explicit
first-order rate inequalities cover all totals and growth rates.

[A necessary dissociation floor](131_switch_floor.md) limits
common norms tested at two output coefficients. The switching
schedule is external to the chemistry.

[Retaining the chemical coefficient](132_chemical_coefficient.md)
allows arbitrarily slow dissociation with all other rates and
totals fixed. It includes two tests using totals directly.

[Free regulator capture](133_regulator_capture.md) covers an OmpR excess
and gives a joint test independent of the regulator total.

[Total phosphorylation](134_total_phosphorylation.md) gives a growth-dependent
reserve of free regulator and an exact inverse test for the measured pool.

[Nucleotide-dependent costs](135_nucleotide_weights.md) give slow and rapid
capture tests with arbitrarily efficient transfer.

[Expansion at fixed capture](136_capture_gap.md) excludes uniform switching
tests in the middle interval. Run the [checker](computations/verify_capture_gap.py)
with SymPy and assertions enabled.

[Uniform slow growth at unequal rates](137_fixed_capture.md) covers all
association constants, dissociation rates of the transfer complex and
totals near a second kinetic centre. Run the [checker](computations/verify_capture_middle.py)
with python-flint and assertions enabled alongside capture137.json.

[All growth rates near unequal kinetics](138_affine_costs.md) uses prices
affine in the fixed equilibrium coefficient. Run the [checker](computations/verify_capture_affine.py)
with python-flint and assertions enabled alongside capture137.json and capture_affine.json.

[Eight nearly equal rates at every growth rate](139_equal_growth.md)
removes the growth condition of 111. Run the [checker](computations/verify_equal_growth.py)
with python-flint and assertions enabled and both equal_growth JSON files.

[Rapid delivery](140_rapid_delivery.md) covers unrestricted capture and
dissociation at double catalytic speed. Run the [checker](computations/verify_rapid_delivery.py)
with python-flint and assertions enabled alongside the three JSON files.

[Unbounded catalytic transfer](141_moving_capture.md) uses four moving
directions. Run the [middle](computations/verify_delivery_middle.py) and
[moving](computations/verify_moving_capture.py) checks with python-flint,
assertions enabled and the accompanying JSON files.

[Unrestricted transfer at slow growth](142_closed_transfer.md) includes
a [dual checker](computations/verify_closed_transfer.py) requiring
python-flint and the three closed_transfer JSON files.

[Moving output rows](143_output_rows.md) uses the [output checker](computations/verify_output_rows.py)
with python-flint and the three output_rows JSON files.

[Quarter-rate tests](144_quarter.md) extend the [output checker](computations/verify_output_rows.py)
with the near and far data files.

[Slow delivery and switching](145_slow_switch.md) explains the lower-end obstruction.

[Explicit slow delivery near the set point](146_output_product.md) uses the product data
with the [output checker](computations/verify_output_rows.py).

[Two-block Bendixson test](147_block_area.md) uses the [area checker](computations/verify_block_area.py)
with python-flint and block_area.json.

[Slow delivery without abundance restrictions](148_supply.md) uses the [peak checker](computations/verify_peak.py)
with Python 3.10 or later and assertions enabled.

[Peak-dependent improvement](149_envelope.md) uses the [envelope checker](computations/verify_peak_envelope.py)
with Python 3.10 or later and assertions enabled.

[Output deficit and growth tests](150_output_tiles.md) use the [polytope checker](computations/verify_output_rows.py) with python-flint and assertions enabled.

[Uniform global convergence](151_output_cover.md) completes the seven-rate neighbourhood using the [polytope checker](computations/verify_output_rows.py) with python-flint and assertions enabled.

[Periodic response dichotomy](153_periodic.md) closes recurrent orbits by varying only the two association rates.

[Periodic threshold theorem](154_periodic_threshold.md) covers small periodic binding changes near the closed threshold for arbitrary rates.

[Dynamic square-root law](155_dynamic_square_root.md) gives the periodic crossover and the frequency dependence of mean output loss.

[Periodic numerical illustration](computations/periodic_example.py) uses NumPy and SciPy.
At unit baseline rates and totals with growth 0.0001, let the association
rate of free OmpR-P be 1 plus a cosine of amplitude 0.05. For periods
2000, 500 and 100 model time units the full equations give mean free
deficits of approximately 3.123%, 2.844% and 2.766%. The leading law
gives 3.214%, 2.914% and 2.832%. These are numerical illustrations
without certified integration error bounds.

[Last failure](156_last_failure.md) gives bounded adjoint and transverse solutions and a matrix measure criterion for the unrestricted question.

[Two-rate growth test](157_two_rates.md) gives global convergence for growth at least seven times autophosphorylation plus three times removal catalysis.

[Effective phosphate supply](158_phosphate_supply.md) gives a growth bound independent of both protein complexes and both totals.

[Three-mode filter](159_three_modes.md) removes ADP release from the phosphate supply test under an exchange comparison.

[Output covariance](160_output_covariance.md) extends the large-free-sensor theorem using the relative occupancy of ADP-bound sensor.

[Two-reaction test](161_flux_form.md) gives a two-dimensional quadratic test at any growth rate and an occupancy formula in a closed class.

[Total output ceiling](162_peak.md) bounds transient and limiting phosphorylation independently of global stability.

[Competing growth and delivery](163_delivery.md) gives a uniform scalar slow-time approximation and the optimal sensor dose.

[Variable growth and delivery](164_variable.md) proves synchronization for arbitrary shared waveforms at slow growth and delivery.

[Output release](165_release.md) controls time variation of the free pool by delivery and dissociation during the memory of the sensor.

[Fixed point index](166_index.md) forces robust triples of periodic responses and a negative index under arbitrarily weak two-rate interventions if convergence fails.

[Free-period action](167_action.md) converts a last failure to small-action periodic solutions of an autonomous polynomial Hamiltonian with a second variation inequality.

[One scalar feedback](168_single_input.md) proves exponential forgetting and output order at prescribed association flux, reducing weak periodic tests to k alone.

[Repeated crossings](169_crossings.md) shows convergence if even one side of the removal complex level is missed asymptotically.

[Single-rate index test](170_one_index.md) forces robust triples with both signs by changing the OmpR-P association alone.

[Effective supply and removal](171_supply.md) gives an explicit growth condition independent of ADP exchange, binding, transfer and totals.

[Temporal Fisher estimate](172_fisher.md) removes the supply restriction from the abundant regulator and fast exchange theorem for every growth rate.

[Finite exchange](173_finite.md) adds a test on total exit from the removal complex independent of its branching probability.

[174](174_latency.md) gives a four-step transient bound, a minimum response time and a ceiling at positive growth.

[175](175_measured.md) proves a global theorem from a 30-fold abundance ratio, moderate phosphorylation and two kinetic comparisons.

[176](176_competition.md) replaces the two kinetic tests by one tradeoff at the same measured scales.

[177](177_rare_adp.md) gives convergence for rare ADP binding, with unrestricted ADP release and removal association. The weak binding proof reduces to a planar flow.

[178](178_rare_return.md) removes both free pool requirements for rare ADP capture with bounded kR/(F+A).

[179](179_unbounded_capture.md) handles slow ADP exchange at every removal association speed and rare binding with a single lower bound on free output.

[180](180_rare_phase.md) proves global convergence for sufficiently rare ADP binding with no further tests on release, removal association, growth or equilibrium.

[181](181_turnover.md) gives two Lean-verified global asymptotic stability tests under the abundance and phosphorylation hypotheses, with no explicit dilution comparison. One is independent of the ADP binding rate. A checked family has unbounded competition at fixed growth and totals.

[182](182_critical.md) proves convergence below and at the undiluted threshold, with matching reciprocal bounds for a weighted deficit at equality.

[183](183_output.md) transfers the critical reciprocal decay to free OmpR-P itself.

[184](184_critical_global.md) proves global asymptotic stability in the critical band at arbitrary positive kinetic rates by a quadratic cone and compactness.

[185](185_subcritical.md) extends the small-dilution theorem uniformly to every positive regulator total below threshold.

[186](186_pool_distance.md) proves an explicit growth test and a single low-regulator interval sufficient for every positive dilution rate.

[187](187_sensor_cuts.md) gives an explicit sensor cutoff uniform in regulator abundance and growth, via projection onto total phosphorylated regulator.

[188](188_copy_projection.md) gives a single stability region near threshold for every transfer association rate.

[189](189_centered_supply.md) gives an explicit growth bound linear in EnvZ and uniform over regulator abundance and all three transfer rates.

[190](190_deficits.md) proves pointwise propagation estimates for the intermediate growth regime.

[191](191_uniform_sensor.md) proves a single sensor cutoff for all transfer binding, regulator totals and growth.

[192](192_filter_pair.md) proves a scalar feedback estimate for two first-order filters and outlines the low-regulator application.

[193](193_either_axis.md) proves global stability near either abundance axis uniformly in growth and transfer association.

[194](194_tents.md) bounds every sensor cut by two relative input amplitudes independently of rate ratios.

[195](195_tent_decay.md) proves exponential relaxation with abundant free regulator pools.

[196](196_removal.md) removes all transfer-side kinetic measurements from one global stability criterion.

[197](197_stock.md) bounds the ADP-side sensor pool and the positive part of the potential on compact cores.

[198](198_occupancy.md) proves global stability with an occupancy correction and allows both ADP exchange rates to become small.

[199](199_return.md) handles rapid return to the ADP branch using a phosphate supply bound.

[200](200_slow_growth.md) extends the rapid return proof to zero growth using the initial free-pool estimate.

[201](201_damping.md) uses catalytic removal as damping and proves a global test at intermediate free ADP occupancy.

[202](202_joint.md) removes the catalytic flux comparison by combining dilution and catalytic damping.

[203](203_share.md) removes the sensor occupancy hypothesis by compensating for bound OmpR-P in the sensor gain.

[204](204_allocation.md) allows a kinetic turnover comparison in place of the growth load bound.

[205](205_cycle.md) proves a residence time test independent of ADP capture and a fixed-total family with unbounded competition.

[206](206_stock_cycle.md) gives a kinetic test independent of ADP capture, transfer kinetics and dilution.

[207](207_peak.md) controls the free output peak and gives a stability test from two rate orderings and two sensor comparisons.

[208](208_flux.md) compares steady fluxes using the full phosphorylation and transfer time.

[209](209_complex.md) separates removal occupancy and ADP stock, allowing two independently slow reaction speeds.

[210](210_capture.md) proves stability from the product of two binding rates with arbitrary other kinetics and totals.

[211](211_saturation.md) removes the sensor total from two stability tests via transfer saturation.

[212](212_lift.md) lifts complete trajectories and removes all auxiliary rate comparisons from a stability test uniform in sensor abundance.

[213](213_release.md) removes the separate association ceiling under a bound on ADP release and gives a fast catalytic removal alternative.

[214](214_separation.md) treats either ordering of ADP release and catalytic removal and confines possible failure at small binding product.

[215](215_response.md) uses an adjoint to lower the growth coefficient to 2 exp(−2) without kinetic comparisons.

[216](216_transit.md) gives tests independent of ADP binding using nucleotide cancellation and a transfer time comparison.
[217](217_tilt.md) proves global stability from 64 k R ≤ m alone, uniformly in the choice of all other positive parameters.
[218](218_exit.md) proves a sufficient dissociation threshold independent of eight kinetic rates.
[219](219_small.md) proves global stability at all positive growth rates for small totals with arbitrary relative abundance.
[220](220_windows.md) certifies the measured-pool theorem from closed traces, with explicit assumptions across conditions.
[221](221_fraction.md) improves the competition and residence comparisons at 35-fold regulator abundance.
[222](222_scaled.md) replaces a positive lower fraction by an absolute phosphorylated pool and permits competition growing with relative abundance.
[223](223_output.md) replaces the chemical exit test by a comparison with a positive closed equilibrium.
[224](224_paired.md) recovers all eleven rates relative to growth and certifies global stability from a closed and growing equilibrium pair.
[225](225_sparse.md) weights the chemical exit requirement by the conditional occupancy of the removal complex.
[226](226_growing.md) tests stability using two growing equilibria at a common dilution rate from totals, phosphorylated pools and complex concentrations.
[227](227_exit_free.md) removes the exit comparison using a bound on the fraction of ADP-loaded sensors holding OmpR-P.
[228](228_energy.md) uses a joint quadratic estimate and a cumulative ADP balance to allow one in 17 ADP-loaded sensors to hold OmpR-P.
[229](229_branch.md) eliminates all nucleotide competition bounds at slow chemical exit and requires only an absolute pool lower bound.
[230](230_catalysis.md) removes the dissociation bound and permits catalytic exit up to fifteen times growth without a competition comparison.
[231](231_flux.md) permits unbounded catalytic rates at low steady removal flux.
[232](232_free.md) allows nearly complete occupancy among ADP-loaded sensors and gives a combined pool test.
[233](233_reserve.md) uses the stationary transfer split to eliminate the complex reading when at least 95% of sensor is free.
[234](234_capacity.md) dispenses with individual sensor measurements when phosphate supply is near replacement of dilution loss.
[235](235_atp.md) includes ATP residence time in the supply bound and permits high ATP occupancy under a rate ordering.
[236](236_lag.md) removes the nucleotide ordering and the output floor with a donor speed bound.
[237](237_excess.md) removes the abundance restriction and permits every interior phosphorylation fraction under two supply comparisons.
[238](238_recycle.md) includes ADP residence and proves convergence with unbounded ATP-cycle capacity relative to replacement.
[239](239_occupancy.md) bounds the two reaction pools and allows simultaneously unbounded catalytic speed and phosphorylation capacity at fixed removal flux.
[240](240_damping.md) retains catalytic damping and permits removal faster than replacement of OmpR-P lost to growth.
[241](241_joint.md) removes the direct flux-to-growth comparison and certifies a fixed rate vector at arbitrarily slow positive growth.
[242](242_relative.md) replaces the nucleotide ordering and donor-to-complex comparison by two bounds on combined occupancy.
[243](243_release.md) controls ADP stock by signed nucleotide extrema and permits arbitrarily strong ATP competition.
[244](244_twin.md) proves global convergence from four equilibrium comparisons with no kinetic or flux tests.
[245](245_donor.md) removes the removal complex from the comparison with free plus ATP-bound sensor.
[246](246_cascade.md) factors the transfer dynamics into two filters and permits six times the relative donor occupancy.
[247](247_mixed.md) matches production and transfer to cover arbitrary donor fractions at high ADP occupancy and strong ATP competition.
[248](248_tight.md) gives a single ADP-bound sensor fraction test at arbitrary positive kinetic rates.
[249](249_passage.md) compares the whole sensor pool before ADP return and relaxes the single occupancy test twentyfold in (E−a)/a.
[250](250_near.md) uses the joint sensor total to permit ADP occupancy down to 50/53 at all positive rates.
[251](251_supply.md) permits arbitrarily large donor relative to ADP when free EnvZ is at least 99 times the donor pool.
[252](252_residence.md) includes ATP-bound EnvZ in the donor test according to relative nucleotide residence times.
[253](253_matched.md) matches catalytic removal to include the entire ATP pool at every nucleotide ordering.
[254](254_balanced.md) cancels both free sensor terms and allows unrestricted donor occupancy for fast ADP release and strong competition.
[255](255_coupled.md) removes the competition condition by tracking the two nucleotide pools together.
[256](256_catalytic.md) removes ATP dissociation from the comparison of ADP release and catalysis.
[257](257_cycle_release.md) permits unbounded productive exit relative to ADP release at fixed effective ATP throughput.
[258](258_cross_peak.md) bounds free ADP-bound sensor by comparing two maxima independently of the release rate.
[259](259_filter_energy.md) improves the uniform donor gain from three to two by a joint energy at simultaneous filter readings.
[260](260_throughput.md) proves global stability even when ADP release falls below effective ATP throughput and 16h≤a.
[261](261_donor_exit.md) replaces the throughput ceiling by a transfer comparison at fixed or growing competition.
[262](262_return.md) removes the nucleotide competition threshold for g≤A at 16h≤a.
[263](263_competition.md) allows both branches arbitrarily fast at 5nE≤R and 16h≤a.
[264](264_weighted.md) discounts competition by dilution and allows n=35 at R=35E.
[265](265_series.md) combines production and transfer times without a competition ceiling.
[266](266_signed.md) bounds sustained ADP variation by the free ADP fraction and inverse competition.
[267](267_scarce.md) proves global convergence at high competition with scarce ADP-bound sensor and unrestricted donor partition.
[268](268_partition.md) removes the ADP fraction ceiling at na≥300E and 100h≤a.
[269](269_band.md) covers every competition ratio at 400h≤a with no other sensor comparison.
[270](270_one_percent.md) allows 100h≤a at every competition ratio.
[271](271_reweighted.md) cancels the direct complex error in the residual and allows 50h≤a at all competition ratios.
[272](272_local_donor.md) localizes the free donor estimate and permits 40h≤a.
[273](273_excursions.md) controls large output excursions by sensor conservation and permits 25h≤a.
[274](274_free_contrast.md) uses free phosphorylated EnvZ to remove the extra rate conditions at 16h≤a.

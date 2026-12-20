# Global convergence of the Fig. 2D EnvZ–OmpR system

**Status on 20 December 2026.** The unrestricted theorem remains open.
The [unit-rate theorem](42_unit_totals.md) covers **both totals arbitrary**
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

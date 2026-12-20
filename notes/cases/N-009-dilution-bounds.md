# N-009 Adaptation error under growth dilution

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-009` |
| Title | Equilibrium trade-offs and uniform sensitivity bounds under balanced growth |
| Kind | research result |
| Addresses | Q-3, G-4 |
| Depends on | N-008 mass-action fields, N-002 deterministic model |
| Dependency requirement | Compiled fields and Mathlib implicit function theorem |
| Produces | Optimal abundance, limits of identification, threshold laws and sensitivity estimates |
| Difficulty | research |
| Status | verified for the models below |
| Implementation status | Phases I–IV verified |
| Implementation evidence | Lean modules linked below |
| Lean evidence | Namespace LeanTheory.CRN.Design.Growth |
| Audit evidence | scripts/check_axioms.lean |
| Last updated | 2026-12-19 |

## Model and programme

In N-008 Fig. 2D dilute all eight species at rate μ and synthesize free EnvZ and
unphosphorylated OmpR at rates μE and μI. Vary effective total I with E and μ fixed.
Measure free OmpR-P. At zero dilution impose the totals separately.

1. Certify the all-rate parametrization, minimum resource requirement, two abundances,
   unique maximum and uniqueness at fixed totals.
2. Prove the threshold law at unit and general rates, optimal abundance limit,
   sensitivity transition and uniform bounds away from the threshold.
3. Compare growth, spontaneous dephosphorylation and weak reverse reactions.
4. Test Fig. 2B and IDHKP–IDH, then abstract the resource and threshold theorems.

See the [derivation](../reasoning/2026-12-19-q3-threshold/06_followup_plan.md)
and [prior art](../reasoning/2026-12-19-q3-threshold/02_literature_review.md).
An O(μ) sensitivity bound fails on any input interval containing the threshold.

## Phase I verified

[EnvZGrowth](../../LeanTheory/Design/EnvZGrowth.lean) proves the all-rate reduction in both
directions (Growth.totals, Growth.covers), the least OmpR requirement (Growth.threshold)
and exactly two abundances for larger totals (Growth.two_abundances).
[EnvZOptimum](../../LeanTheory/Design/EnvZOptimum.lean) proves Growth.optimum and
Growth.unique_equilibrium for every positive rate vector and positive dilution.
The maximum is over positive equilibria at fixed I. Attraction is a separate question.
The four main declarations depend only on propext, Classical.choice and Quot.sound.

## Phase II verified

For fixed positive rates and E the output is the unique equilibrium free OmpR-P.
[EnvZScaling](../../LeanTheory/Design/EnvZScaling.lean) regularizes the scalar equation
at m = t². Growth.transition gives a C² branch near each scaled input.
[EnvZSensitivity](../../LeanTheory/Design/EnvZSensitivity.lean) proves the uniform
transition on compact d sets (Growth.uniform_transition), Growth.threshold_law
and Growth.unit_threshold. At I=Y the deficit is √(K m)+O(m), K=Y(E+Y)(u+v/E)
in the notation of the plan. Sensitivity is 1/2+O(√m).
[EnvZInterior](../../LeanTheory/Design/EnvZInterior.lean) proves Growth.uniform_interior
on every compact subset of I>Y. Both error and sensitivity are O(m).
[EnvZBest](../../LeanTheory/Design/EnvZBest.lean) proves Growth.K_gap and
Growth.optimum_limit. The exact optimizer at I=Y converges to √(Yv/u).
All six audited declarations depend only on the three standard axioms.
Bounds are uniform in input for each fixed positive rate vector and E.
[EnvZBoxes](../../LeanTheory/Design/EnvZBoxes.lean) strengthens these estimates.
Boxes.compact_transition allows a compact set of triples (d,k,E) with positive k,E.
Boxes.compact_interior allows a compact set of triples (I,k,E) with I>Y(k).
[EnvZFeasibility](../../LeanTheory/Design/EnvZFeasibility.lean) proves closed_feasible
for arbitrary positive rates and positive sensor total.

## Phase III verified

[EnvZLoss](../../LeanTheory/Design/EnvZLoss.lean) uses a common ε times the five
coefficients M (balanced growth), L (free output dephosphorylation), and j5,j8,j11
(reverses of the three irreversible steps). Totals are imposed also for M=0.
For S=M+k4 j5/(k4+k5), R=M+L, and SE+RY>0, Loss.joint_law and Loss.coeff_eq
give a positive equilibrium with deficit √(ε Y(SE+RY)(u+v/E)) + O(ε).
This is local existence. The global uniqueness result covers balanced growth alone.
Loss.opposite proves opposite monotonicities of the coefficient for pure reverse
autophosphorylation and pure spontaneous loss. Loss.mixed_optimum gives the strict
minimum at √(RYv/(Su)) when S,R>0. Loss.identifiable and Loss.ambiguity separate
calibrated and unknown rates. The six declarations use only standard axioms.

## Phase IV verified

- [Abundance](../../LeanTheory/Design/Abundance.lean) gives Chart.sharp, Chart.pair and
  peak_of_charts. A positive, strictly decreasing abundance coordinate with inverse cost
  C+A/s+Bs leads to a single peak if the minimum cost increases through the requested total.
  The ADP and ATP models instantiate this criterion via adpChart and ATP.chart.
- [ATPGrowth](../../LeanTheory/Design/ATPGrowth.lean) proves ATP.optimum and
  ATP.threshold_law for Fig. 2B with balanced supply into free EnvZ and OmpR.
- [IDHGrowth](../../LeanTheory/Design/IDHGrowth.lean) proves IDH.threshold_law and
  IDH.no_optimum with synthesis into free enzyme and inactive IDH. At every fixed positive
  total, higher enzyme abundance raises free active output. IDH.active_only proves
  that supplying only active IDH requires the free output to exceed the ideal set point
  at every positive equilibrium. There is no positive threshold equilibrium in that variant.
- [EnvZBoundOutput](../../LeanTheory/Design/EnvZBoundOutput.lean) proves BoundOutput.sharp.
  At unit rates and unit dilution the combined output x₆+x₇ in Fig. 2D has supremum I/3,
  which no finite positive abundance attains. This disproves transfer of the free-output
  optimum to that observation convention in general.
- Growth.power_law gives exponent 1/n under smoothness, positive constant limiting
  coefficient and reconstruction hypotheses. These are sufficient conditions.
  [ACRPowers](../../LeanTheory/Design/ACRPowers.lean) verifies a mass-action family
  realizing every exponent 1/(n+2) for natural n. Powers.sensitivity gives the local
  slope (n+1)y/(1+(n+1)y) at total 1, with y the equilibrium concentration of A.
  Higher molecularity examples illustrate the mathematics.

## Scope

No attraction, organism-level optimization or empirical discrimination follows from these
equilibrium calculations. The ATP and IDH threshold laws give existence and a quantitative
error estimate. The global uniqueness theorem here is for the balanced ADP system.
The graph in docs/growth.js is a numerical illustration independent of the proofs.

## Fig. 2D stability update, 19 December 2026

The [computer-assisted proof](../reasoning/2026-12-19-growth-stability/05_final_manuscript.md) establishes local exponential stability
for all positive rates, in the full space under positive balanced dilution and
within the fixed-total class at zero dilution, at every positive equilibrium.
The two equilibrium bounds compile in a Lean draft. The polynomial certificate
uses exact integer arithmetic outside Lean. Full formalization remains open.

## Global convergence update, 19 December 2026

The [partial proof](../reasoning/2026-12-19-global-convergence/04_execution_trace.md) covers the Fig. 2D
unit-rate benchmark for all dilution rates and the crossover near threshold
for arbitrary positive reaction rates. The [obstruction report](../reasoning/2026-12-19-global-convergence/05_failure_report.md)
details the unresolved interior problem and exact limitations of two methods.
The global results have not been formalized in Lean.

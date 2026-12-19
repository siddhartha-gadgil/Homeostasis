# N-009 Adaptation error under growth dilution

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-009` |
| Title | Uniform bounds `|dX_o*/dI| ≤ C(μ)` for ACR networks perturbed by dilution `−μ x` |
| Kind | research approach |
| Addresses | `Q-3`, `G-4` |
| Depends on | `N-008` (exact model), `N-007` (determinant formula, compiled), `N-002` (dilution field), `N-011` (certificates for bounds) |
| Dependency requirement | compiled determinant formula; compiled EnvZ/OmpR model; for conditional exploration, informal versions suffice |
| Produces | precise formulation of Q-3; explicit `det H / det J` for the diluted model; candidate bound `C(μ)` with its parameter domain; certificate (polynomial inequality) or counterexample to uniformity |
| Difficulty | research |
| Status | exploratory |
| Implementation status | Phases I–III verified |
| Implementation evidence | See Phase I below |
| Lean evidence | EnvZGrowth, EnvZOptimum |
| Audit evidence | not audited |
| Last updated | 2026-12-19 — model selected |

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
The conjectured O(μ) sensitivity on compact boxes may fail at the threshold.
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
Joint uniformity over varying rate boxes remains an extension.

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

Phase IV remains open.

# Stability of balanced EnvZ–OmpR (N-009, Q-3)

> Prove the dynamical stability; stop if you find a counterexample or if some mathematical obstruction cannot be overcome and progress on it has halted after thinking at least 30 minutes.

PROBLEM_SOLVING / WITH_LEAN / AUTONOMOUS. Principal target is local exponential stability in the full space for the unique positive equilibrium of the Fig. 2D growth system, all positive rates and totals and positive dilution. No claim of global convergence.

[Proof-ready manuscript](05_final_manuscript.md) · [Exact certificate](computations/certify.py) · [Lean bounds](lean/Bounds.lean)

## Lean coverage, 26 December 2026

The remaining external inputs to the local proof are strict positivity of
Hurwitz minors 3, 4 and 5. The goal is to remove those inputs in order.
The following modules all use the namespace
`LeanTheory.CRN.Design.Growth.Jacobian`.

- [GrowthJacobian](../../../LeanTheory/Design/EnvZGrowthJacobian.lean)
  derives the balance identity and three inequalities from positive steady
  states, including zero growth.
- [GrowthBlock](../../../LeanTheory/Design/EnvZGrowthBlock.lean)
  proves the derivative, reduction, two dilution eigenvalues and nonlinear
  estimates conditional on the six-dimensional Hurwitz test.
- [GrowthResolvent](../../../LeanTheory/Design/EnvZGrowthResolvent.lean)
  factors the determinant, proves the first minor and constant coefficient
  positive and connects the matrix to the degree-six Routh criterion.
- [GrowthMinors](../../../LeanTheory/Design/EnvZGrowthMinors.lean)
  proves all seven descending coefficients by `block_coeff` and the second
  minor by `second_positive`. The remaining inputs are explicit in
  `of_three_minors`.

For the third minor, the grouped formula in `raw` separates the only
negative contribution in the coefficient of degree one, namely
−HJBLO. In Δ₃ this contributes −u₁HJBLO. Try cancelling it against
the positive products in u₃Δ₂ and u₁u₅ before expanding. A separate
shift identity can isolate the effects of growth. Verify all comparisons
against the actual block coefficients.

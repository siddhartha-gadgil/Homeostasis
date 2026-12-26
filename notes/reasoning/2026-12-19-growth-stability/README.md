# Stability of balanced EnvZ–OmpR (N-009, Q-3)

> Prove the dynamical stability; stop if you find a counterexample or if some mathematical obstruction cannot be overcome and progress on it has halted after thinking at least 30 minutes.

PROBLEM_SOLVING / WITH_LEAN / AUTONOMOUS. Principal target is local exponential stability in the full space for the unique positive equilibrium of the Fig. 2D growth system, all positive rates and totals and positive dilution. No claim of global convergence.

[Proof-ready manuscript](05_final_manuscript.md) · [Exact certificate](computations/certify.py) · [Lean bounds](lean/Bounds.lean)

## Lean coverage, 26 December 2026

The sole remaining external input for local stability is strict positivity of
the fifth Hurwitz minor at a positive equilibrium.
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
  minor by `second_positive`.
- [GrowthQuartic](../../../LeanTheory/Design/EnvZGrowthQuartic.lean)
  and [GrowthThird](../../../LeanTheory/Design/EnvZGrowthThird.lean)
  prove the third minor positive at every positive state. The remaining
  inputs are explicit in `of_two_minors`. See the
  [grouped proof](06_third_minor.md) for the algebra and growth shift.
- [GrowthFourth](../../../LeanTheory/Design/EnvZGrowthFourth.lean)
  derives the fourth sign from the fifth. The [determinant argument](07_fourth_minor.md)
  reduces the local conclusion to the single hypothesis of `of_fifth`.
- [GrowthLinear](../../../LeanTheory/Design/EnvZGrowthLinear.lean)
  proves strict positivity of the linear coefficient at equilibrium using
  the removal bound. It also gives a scalar form of the remaining test.
  With the [same notation](07_fourth_minor.md), `fifth_identity` gives
  $a^2t=cv g-ag^2-ev^2$. Since $v>0$, it suffices to prove
  $a(g/v)^2+e<c(g/v)$ by `of_quadratic`. This last inequality is open
  in Lean.
- [GrowthCorners](../../../LeanTheory/Design/EnvZGrowthCorners.lean)
  replaces the adaptive reductions with [four explicit polynomial signs](08_corners.md).
  Lean proves the interpolation, all bounds and the implication to stability.
  The four coefficient checks are external.

### Work toward kernel checks

[KronSigns](../../../LeanTheory/Certificates/KronSigns.lean) proves that a
single bit mask checks all coefficient signs in a bounded block of signed
integers. It includes an application to bivariate Kronecker substitution.

[KronSupport](../../../LeanTheory/Certificates/KronSupport.lean) and
[KronBlocks](../../../LeanTheory/Certificates/KronBlocks.lean) extend the
check to arbitrary multivariate supports. [GrowthForm](../../../LeanTheory/Design/EnvZGrowthForm.lean)
connects the expression trees to the four actual sign tests. See
[the block verification record](09_blocks.md) for coverage. The prefix and the four linear blocks are verified. The remaining
checks are being run with the [block driver](computations/verify_blocks.py).

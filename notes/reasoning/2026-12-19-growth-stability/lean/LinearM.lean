import LeanTheory.Design.EnvZGrowthSlice

/-! Terms linear in M and independent of the other three removal variables.
Run this standalone check with one Lean worker to limit memory consumption. -/

namespace LeanTheory.CRN.Design.Growth.Jacobian

/-- All four corrected determinants have nonnegative coefficients in the M block. -/
theorem linearM_check (i j : Bool) : RemovalCheck i j 0 1 0 0 := by
  unfold RemovalCheck
  cases i <;> cases j <;> kernel_fact

#print axioms linearM_check

end LeanTheory.CRN.Design.Growth.Jacobian

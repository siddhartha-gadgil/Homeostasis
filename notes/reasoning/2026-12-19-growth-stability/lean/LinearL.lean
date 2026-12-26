import LeanTheory.Design.EnvZGrowthSlice

/-! Terms linear in L and independent of the other three removal variables.
Run this standalone check with one Lean worker to limit memory consumption. -/

namespace LeanTheory.CRN.Design.Growth.Jacobian

/-- All four corrected determinants have nonnegative coefficients in the L block. -/
theorem linearL_check (i j : Bool) : RemovalCheck i j 1 0 0 0 := by
  unfold RemovalCheck
  cases i <;> cases j <;> kernel_fact

#print axioms linearL_check

end LeanTheory.CRN.Design.Growth.Jacobian

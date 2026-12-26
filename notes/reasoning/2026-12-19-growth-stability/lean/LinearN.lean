import LeanTheory.Design.EnvZGrowthSlice

/-! Terms linear in N and independent of the other three removal variables.
Run this standalone check with one Lean worker to limit memory consumption. -/

namespace LeanTheory.CRN.Design.Growth.Jacobian

/-- All four corrected determinants have nonnegative coefficients in the N block. -/
theorem linearN_check (i j : Bool) : RemovalCheck i j 0 0 1 0 := by
  unfold RemovalCheck
  cases i <;> cases j <;> kernel_fact

#print axioms linearN_check

end LeanTheory.CRN.Design.Growth.Jacobian

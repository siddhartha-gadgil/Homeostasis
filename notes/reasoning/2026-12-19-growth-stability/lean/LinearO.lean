import LeanTheory.Design.EnvZGrowthSlice

/-! Terms linear in O and independent of the other three removal variables.
Run this standalone check with one Lean worker to limit memory consumption. -/

namespace LeanTheory.CRN.Design.Growth.Jacobian

/-- All four corrected determinants have nonnegative coefficients in the O block. -/
theorem linearO_check (i j : Bool) : RemovalCheck i j 0 0 0 1 := by
  unfold RemovalCheck
  cases i <;> cases j <;> kernel_fact

#print axioms linearO_check

end LeanTheory.CRN.Design.Growth.Jacobian

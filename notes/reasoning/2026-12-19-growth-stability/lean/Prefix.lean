import LeanTheory.Design.EnvZGrowthForm

/-! Larger initial block of the four polynomial checks. Run from the repository
root with `lake env lean notes/reasoning/2026-12-19-growth-stability/lean/Prefix.lean`.
This file is separate because its kernel check uses about 10 GiB of memory. -/

namespace LeanTheory.CRN.Design.Growth.Jacobian

open LeanTheory.Certificates.Kron2 LeanTheory.Certificates.KronExpr

/-- Verify all terms independent of L, M, N and O, including the dependence
on the two endpoint choices through H and J. -/
theorem corner_prefix_nine (i j : Bool) : SectionChecked i j 0 (6 ^ 9) 24 := by
  refine ⟨by norm_num, ?_⟩
  rw [Ex.prefix_eval _ (by norm_num) (by norm_num) (corner_degrees i j).1]
  cases i <;> cases j <;> kernel_fact

#print axioms corner_prefix_nine

end LeanTheory.CRN.Design.Growth.Jacobian

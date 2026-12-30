import LeanTheory.Certificates.RouthHurwitz6

namespace LeanTheory.CRN
open Matrix
noncomputable section
variable (a b c d e f : ℝ)

/-- Zero-based indices for the paper's one-based entry u_(2j-i). -/
def hurwitzBlock (a b c d e f : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i.val ≤ 2*j.val+1 then
      match 2*j.val+1-i.val with
      | 0 => 1
      | 1 => a
      | 2 => b
      | 3 => c
      | 4 => d
      | 5 => e
      | 6 => f
      | _ => 0
    else 0

set_option maxHeartbeats 4000000 in
theorem det_hurwitz_1 : (hurwitzBlock a b c d e f 1).det = a := by
  norm_num [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
    Matrix.submatrix_apply, hurwitzBlock]
#print axioms det_hurwitz_1

set_option maxHeartbeats 4000000 in
theorem det_hurwitz_2 : (hurwitzBlock a b c d e f 2).det = hurwitz6Δ₂ a b c := by
  norm_num [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
    Matrix.submatrix_apply, hurwitzBlock, hurwitz6Δ₂]
  ring
#print axioms det_hurwitz_2

set_option maxHeartbeats 4000000 in
theorem det_hurwitz_3 : (hurwitzBlock a b c d e f 3).det = hurwitz6Δ₃ a b c d e := by
  norm_num [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
    Matrix.submatrix_apply, hurwitzBlock, hurwitz6Δ₃]
  ring
#print axioms det_hurwitz_3

set_option maxHeartbeats 4000000 in
theorem det_hurwitz_4 : (hurwitzBlock a b c d e f 4).det = hurwitz6Δ₄ a b c d e f := by
  norm_num [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
    Matrix.submatrix_apply, hurwitzBlock, hurwitz6Δ₄]
  ring
#print axioms det_hurwitz_4

set_option maxHeartbeats 4000000 in
theorem det_hurwitz_5 : (hurwitzBlock a b c d e f 5).det = hurwitz6Δ₅ a b c d e f := by
  norm_num [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
    Matrix.submatrix_apply, hurwitzBlock, hurwitz6Δ₅]
  ring
#print axioms det_hurwitz_5
end
end LeanTheory.CRN

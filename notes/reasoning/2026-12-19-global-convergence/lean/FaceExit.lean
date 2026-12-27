import FaceReturn
namespace GlobalEnvZ.Priced.Face
open Nine LeanTheory.CRN.Design
open Equal (rates)
noncomputable section

variable {n b I J l m E R : ℝ}

theorem one_rate (hn : 1 ≤ n) (cover : Cover n) (hb : 0 < b) (hi : 0 < I)
    (hj : 0 < J) (hl : 0 < l) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y (rates b I J l) < R)
    (test : 1/n ≤ max (J+I) (b*(R-E-1/l))) :
    ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R x := by
  apply totals hn cover hb hi hj hl hm he hr hy
  have hp := zero_lt_one.trans_le hn
  rcases le_max_iff.mp test with exit|reserve
  · apply le_trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (le_max_left _ _)) (le_max_left _ _))
    rw [max_mul_of_nonneg _ _ (by positivity : 0 ≤ 1/n)]
    have e : n*J*(1/n) = J := by field_simp
    rw [zero_mul,sub_mul,e,one_mul]
    exact max_le hi.le (by linarith)
  exact (mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _)
    (sub_nonpos.mpr (reserve.trans (le_max_right _ _)))).trans hi.le

#print axioms one_rate
end
end GlobalEnvZ.Priced.Face

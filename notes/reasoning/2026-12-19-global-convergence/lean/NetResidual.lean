import NetRaw
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory Both
variable {n : ℝ}
variable {z v : Species}

theorem filter_cost {a b : ℝ} (X Y : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) :
    a*Y*(X-Y) ≤ b/2*X^2 := by
  linarith only [mul_nonneg ha (sq_nonneg (X-Y)),mul_nonneg ha (sq_nonneg Y),
    mul_le_mul_of_nonneg_right hb (sq_nonneg X)]

theorem residual (band : Band k n) (row : System k n x p z v) :
    (1/n*Y z*Y v ≤ Y z*(X z-Y z+z 5)+(X z)^2/20+(U z)^2/60) ∧
    (1/n*U z*U v ≤ U z*(Y z-U z+z 5)+(Y z)^2/60) := by
  have pn : 0 < n := by linarith [band.big]
  constructor
  · apply le_of_mul_le_mul_left _ pn
    rw [row.atp]
    have e : n*(1/n*Y z*(k 2*(X z-Y z)+k 3*(U z-Y z)+n*z 5-Y z)) =
        Y z*(k 2*(X z-Y z)+k 3*(U z-Y z)+n*z 5-Y z) := by field_simp
    rw [e]
    linarith only [filter_cost (X z) (Y z) (sub_nonneg.mpr band.cl)
      (show k 2-n ≤ 3 by linarith [band.cu]),filter_cost (U z) (Y z) (band.pos 3).le band.d,
      mul_le_mul_of_nonneg_right band.big (sq_nonneg (X z)),
      mul_le_mul_of_nonneg_right band.big (sq_nonneg (U z)),sq_nonneg (Y z)]
  · apply le_of_mul_le_mul_left _ pn
    rw [row.total]
    rw [show n*(1/n*U z*(k 4*(Y z-U z)+n*z 5-U z)) =
      U z*(k 4*(Y z-U z)+n*z 5-U z) by field_simp]
    linarith only [filter_cost (Y z) (U z) (sub_nonneg.mpr band.fl)
      (show k 4-n ≤ 1 by linarith [band.fu]),
      mul_le_mul_of_nonneg_right band.big (sq_nonneg (Y z)),sq_nonneg (U z)]

end Wide
#print axioms Wide.residual
end
end GlobalEnvZ.Crossing.Net

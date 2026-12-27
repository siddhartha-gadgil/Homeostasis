import NetRaw
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}
variable {z v : Species}

theorem residual (band : Region k n) (row : System k n x p z v) :
    (1/k 2*Y z*Y v ≤ Y z*(X z-Y z+(n/k 2)*z 5)+(U z)^2/24) ∧
    (1/k 4*U z*U v ≤ U z*(Y z-U z+(n/k 4)*z 5)) := by
  have pc := band.pos 2
  have pf := band.pos 4
  constructor
  · rw [row.atp,one_div,inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ pc]
    have h : k 3*Y z*(U z-Y z) ≤ k 2*(U z)^2/24 := by
      linarith only [mul_nonneg (band.pos 3).le (sq_nonneg (U z-2*Y z)),
        mul_le_mul_of_nonneg_right band.release (sq_nonneg (U z))]
    linarith only [h,sq_nonneg (Y z),
      congrArg (fun s => s*(Y z*z 5)) (div_mul_cancel₀ n pc.ne')]
  · rw [row.total,one_div,inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ pf]
    linarith only [sq_nonneg (U z),congrArg (fun s => s*(U z*z 5)) (div_mul_cancel₀ n pf.ne')]

theorem fraction (band : Region k n) :
    n/k 2 ∈ Icc (0:ℝ) 1 ∧ n/k 4 ∈ Icc (0:ℝ) 1 := by
  have pn : 0 < n := by linarith [band.big]
  exact ⟨⟨(div_pos pn (band.pos 2)).le,(div_le_one (band.pos 2)).mpr band.cl⟩,
    ⟨(div_pos pn (band.pos 4)).le,(div_le_one (band.pos 4)).mpr band.fl⟩⟩

end Wide
#print axioms Wide.residual
end
end GlobalEnvZ.Crossing.Net

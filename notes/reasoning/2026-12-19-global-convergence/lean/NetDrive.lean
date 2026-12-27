import NetResidual
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory Both
variable {n : ℝ}
variable {z v : Species}

theorem capture (band : Band k n) (row : System k n x p z v) (pd : 0 ≤ k 5*p 3) :
    1/n*z 5*v 5 ≤ -(1/n*(k 5*x 4))*z 5*(U z+z 5)-
      k 5*p 3*(1/n*V z)*z 5-(z 5)^2 := by
  have pn : 0 < n := by linarith [band.big]
  rw [row.complex]
  linarith only [mul_nonneg (mul_nonneg (one_div_pos.mpr pn).le
    (add_nonneg (add_nonneg pd (band.pos 6).le) one_pos.le)) (sq_nonneg (z 5)),
    congrArg (fun a => a*(z 5)^2) (one_div_mul_cancel pn.ne')]

theorem drive (band : Band k n) (row : System k n x p z v)
    (pd : 0 ≤ k 5*p 3) (ud : k 5*p 3 ≤ 3/5) (g : 15/8 ≤ 1/n*(k 5*x 4)) :
    let D := U z+z 5
    1/n*D*(U v+v 5) ≤ D*(Y z-U z)-15/8*D^2-k 5*p 3*(1/n*V z)*D+
      (Y z)^2/60+(U z)^2/30 := by
  intro D
  have pn : 0 < n := by linarith [band.big]
  have e : U v+v 5 = k 4*Y z+(k 5*p 3+k 6-k 4)*U z-
      (k 5*x 4+1+k 6+k 5*p 3)*D-k 5*p 3*V z := by
    rw [row.total,row.complex]
    unfold D; ring
  rw [e]
  have f := sub_nonneg.mpr band.fl
  have u := show k 4-n ≤ 1 by linarith [band.fu]
  have t := add_nonneg pd (band.pos 6).le
  have a : (k 4-n)*D*(Y z-U z)+(k 5*p 3+k 6)*D*U z-(1+k 6+k 5*p 3)*D^2 ≤
      (Y z)^2/2+(U z)^2 := by
    linarith only [mul_nonneg f (sq_nonneg (D-Y z)),mul_nonneg f (sq_nonneg (D+U z)),
      mul_nonneg t (sq_nonneg (2*D-U z)),mul_nonneg t (sq_nonneg D),
      mul_le_mul_of_nonneg_right u (sq_nonneg D),mul_le_mul_of_nonneg_right u (sq_nonneg (Y z)),
      mul_le_mul_of_nonneg_right u (sq_nonneg (U z)),
      mul_le_mul_of_nonneg_right (show k 5*p 3+k 6 ≤ 2 by linarith [band.i]) (sq_nonneg (U z)),
      mul_nonneg t (sq_nonneg (U z))]
  have l := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 30) band.big
  linarith only [mul_le_mul_of_nonneg_left a (one_div_pos.mpr pn).le,
    mul_le_mul_of_nonneg_right l (sq_nonneg (Y z)),mul_le_mul_of_nonneg_right l (sq_nonneg (U z)),
    mul_le_mul_of_nonneg_right g (sq_nonneg D),
    congrArg (fun b => b*(D*(Y z-U z))) (one_div_mul_cancel pn.ne')]

end Wide
#print axioms Wide.drive
end
end GlobalEnvZ.Crossing.Net

import NetWidth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}
variable {z v : Species}

def top (a X Y : ℝ) :=
  (1/4+a^2/90-a)*X^2+(21/400*a+1/500)*Y^2

theorem remainder (band : Region k n) (row : System k n x p z v)
    (lu : 0 ≤ k 8*p 0) (uu : n*(k 8*p 0) ≤ 8) (ns : 0 ≤ k 8*x 6) (a : ℝ) (pa : 5 ≤ a) :
    let P := 1/n*V z
    (1/n)^2*(V z*V v)+1/25*(z 0*v 0)+a*(X z*X v)+1/8*P^2 ≤
    P*z 5-1/2*P^2+top a (X z) (Y z) := by
  intro P
  have pn : 0 < n := by linarith [band.big]
  have pe := one_div_pos.mpr pn
  have ne := one_div_mul_cancel pn.ne'
  have eu : k 8*p 0 ≤ 4/15 := by
    linarith only [uu,mul_le_mul_of_nonneg_right band.big lu]
  have r := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 30) band.big
  have o : k 10*(1/n) ≤ 1/3 := by linarith only [r,mul_le_mul_of_nonneg_right band.cat pe.le]
  have c : -k 10*(1/n)*P*X z ≤ 1/8*P^2+2/9*(X z)^2 := by
    linarith only [sq_nonneg (P+4*k 10*(1/n)*X z),mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_pos (band.pos 10) pe).le o 2) (sq_nonneg (X z))]
  let j := k 10*(1/n)-1/25*(n*(k 8*p 0))
  have u : j ≤ 1/3 := by unfold j; linarith only [o,mul_nonneg pn.le lu]
  have l : -1/3 ≤ j := by unfold j; linarith only [mul_pos (band.pos 10) pe,uu]
  have b : j*P*z 0 ≤ 1/4*P^2+1/9*(z 0)^2 := by
    linarith only [sq_nonneg (P-2*j*z 0),mul_nonneg (mul_nonneg (sub_nonneg.mpr u)
      (sub_nonneg.mpr l)) (sq_nonneg (z 0))]
  have w : 1/25*(k 8*p 0)*X z*z 0 ≤ 3/500*((X z)^2+(z 0)^2) := by
    linarith only [mul_nonneg lu (sq_nonneg (X z-z 0)),mul_le_mul_of_nonneg_right eu
      (add_nonneg (sq_nonneg (X z)) (sq_nonneg (z 0))),sq_nonneg (X z),sq_nonneg (z 0)]
  have vq : 1/n*V v = z 5-k 10*(1/n)*X z+k 10*(1/n)*z 0-P := by
    rw [row.pool]; unfold P; linarith only [congrArg (fun t => t*z 5) ne]
  have vp : n*P = V z := by unfold P; field_simp
  have v0 := mul_le_mul_of_nonneg_right (show 8 ≤ k 9+k 10+k 0 by
    linarith [band.pos 9,band.pos 0,band.floor]) (sq_nonneg (z 0))
  rw [row.adp,row.sensor]
  unfold top
  unfold j at b
  linarith only [congrArg (fun t => P*t) vq,show (1/n)^2*(V z*V v) = P*(1/n*V v) by
    unfold P; ring,congrArg (fun t => t*(k 8*p 0)*z 0) vp,c,b,w,v0,width band a pa (X z) (Y z) (z 0),
    mul_nonneg (add_nonneg lu ns) (sq_nonneg (z 0)),sq_nonneg (X z),sq_nonneg (z 0)]

end Wide
#print axioms Wide.remainder
end
end GlobalEnvZ.Crossing.Net

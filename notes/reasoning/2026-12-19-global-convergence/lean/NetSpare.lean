import NetPetite
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory Both
variable {n : ℝ}
variable {z v : Species}

theorem spare (band : Band k n) (row : System k n x p z v) (ns : 0 ≤ k 8*x 6)
    (pd : 0 ≤ k 5*p 3) (ud : k 5*p 3 ≤ 3/5)
    (lg : 0 ≤ k 5*x 4) (ug : k 5*x 4 ≤ 2)
    {w t : ℝ} (nw : 0 ≤ w) (safe : Safe (w*(k 8*p 0)) t)
    (q : 0 ≤ light w (w*(k 8*p 0)) t (X z) (Y z) (U z) (z 0)) :
    work (pick 5) 1 1400 (500*(1/n)) (500*(1/n)) w (2*n) z v ≤ 0 := by
  obtain ⟨d,g⟩ := residual band row
  have pn : 0 < n := by linarith [band.big]
  have h := allowance (s := 130*(1-2*(k 5*p 3))) (by linarith) (by linarith) safe
    (V z) (n*z 5/130) (X z) (z 0)
  have pair (r T : ℝ) (l : -50/3*n ≤ r) (u : r ≤ 50/3*n) :
      r*T*z 5 ≤ 3/4*(n*z 5)^2+95*T^2 := by
    linarith only [sq_nonneg (r*z 5-190*T),sq_nonneg (n*z 5),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l)) (sq_nonneg (z 5))]
  have yh := pair 500 (Y z) (by linarith) (by linarith [band.big])
  have uh := pair (500-2*n*(k 5*x 4)) (U z)
    (by linarith [mul_le_mul_of_nonneg_left ug pn.le])
    (by linarith [band.big,mul_nonneg pn.le lg])
  have nn : 0 ≤ n*(k 5*x 4+k 5*p 3+k 6+1)*(z 5)^2 :=
    mul_nonneg (mul_nonneg pn.le (by linarith [band.pos 6])) (sq_nonneg _)
  unfold light at q
  unfold work
  change _+2*n*(z 5*v 5)+_+_+_+_+_ ≤ 0
  rw [row.pool,row.sensor,row.adp,row.complex]
  linarith only [q,h,yh,uh,d,g,nn,mul_nonneg (mul_nonneg nw ns) (sq_nonneg (z 0)),
    sq_nonneg (U z),sq_nonneg (Y z)]

end Wide
#print axioms Wide.spare
end
end GlobalEnvZ.Crossing.Net

import NetAllowance
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Both
variable {b k : ℝ}
local notation "K" => rates b k
local notation "SteadyAt" => Growth.PositiveSteady K 1 3.2 500 p

variable {z v : Species}

theorem complex_loss (row : Motion b k x p z v) (nk : 0 ≤ k*x 6)
    (ld : 0 ≤ b*p 3) (ud : b*p 3 ≤ 1) {a d g w t : ℝ}
    (nw : 0 ≤ w) (safe : Safe (w*(k*p 0)) t)
    (q : 0 ≤ slow a d g w (w*(k*p 0)) t (b*x 4) (X z) (Y z) (U z) (z 5) (z 0)) :
    power (pick 5) a d g w 200 z v ≤ 0 := by
  have h := allowance (s := 130-200*(b*p 3)) (by linarith) (by linarith) safe
    (V z) (z 5) (X z) (z 0)
  unfold power
  change V z*V v+200*(z 5*v 5)+_+_+_+_+_ ≤ 0
  rw [row.pool,row.adp,row.sensor,row.atp,row.total,row.complex]
  norm_num [slow] at q ⊢
  linarith only [q,h,mul_nonneg (mul_nonneg nw nk) (sq_nonneg (z 0)),
    mul_nonneg ld (sq_nonneg (z 5))]

theorem dissipation (row : Motion b k x p z v) (nk : 0 ≤ k*x 6)
    {c : ℝ} (lc : 300 ≤ c) (uc : c ≤ 700) (price : c*(b*p 3) = 130)
    (l : 204 ≤ b*x 4) (lu : 0 ≤ k*p 0) (uu : k*p 0 ≤ 1/20) :
    power (total+pick 5) 180000 440 460 300 c z v ≤ 0 := by
  have h := allowance (s := -130) (by norm_num) (by norm_num)
    (show Safe (300*(k*p 0)) 100 from Or.inr ⟨by linarith,by linarith,rfl⟩)
    (V z) (U z) (X z) (z 0)
  have q := corners lc uc (show 0 ≤ 300*(k*p 0) by linarith) (by linarith)
    (X z) (Y z) (U z) (U z+z 5) (z 0)
  have extra := mul_nonneg (mul_nonneg (show 0 ≤ c by linarith) (sub_nonneg.mpr l))
    (sq_nonneg (U z+z 5))
  unfold power
  change V z*V v+c*((U z+z 5)*(U v+v 5))+_+_+_+_+_ ≤ 0
  rw [row.pool,row.adp,row.sensor,row.atp,row.total,row.complex]
  norm_num [fast] at q ⊢
  linarith only [q,h,extra,mul_nonneg nk (sq_nonneg (z 0)),
    congrArg (fun t => t*((U z+z 5)*(V z+z 5))) price]

end Both
#print axioms Both.dissipation
end
end GlobalEnvZ.Crossing.Net

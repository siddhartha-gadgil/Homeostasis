import NetSlowCoreBoundaryMixLimit
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Transfer

def loss (O B N J m r y Y : ℝ) :=
  O * (y-Y + Y*(Real.log Y-Real.log y)) -
    (B+N)/B * (O*J/B * Real.log Y + m*r)

variable {O B N J r y Y h d w a : ℝ}

theorem loss_deriv {u v z : ℝ → ℝ}
    (dr : HasDerivAt u d s) (dy : HasDerivAt v w s) (dz : HasDerivAt z (-(B/O)*d) s)
    (ho : 0 < O) (hb : 0 < B) (hy : 0 < v s) (hz : 0 < z s) (N J m : ℝ) :
    HasDerivAt (fun t => loss O B N J m (u t) (v t) (z t))
      (-(B*d)*(Real.log (z s)-Real.log (v s)) + O*w*(1-z s/v s) +
       (B+N)/B * (J/z s-m)*d) s := by
  unfold loss
  convert (((dy.sub dz).add (dz.mul ((dz.log hz.ne').sub (dy.log hy.ne')))).const_mul O).sub
    ((((dz.log hz.ne').const_mul (O*J/B)).add (dr.const_mul m)).const_mul ((B+N)/B)) using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem loss_gap (ho : 0 < O) (hb : 0 < B) (hn : 0 < N) (hj : 0 ≤ J)
    (hy : 0 < y) (hz : 0 < Y) (e : d = O*(Y-y)) (f : d = B*h+m*y-J)
    (g : w = J+N*h-a*y-m*y) :
    -(B*d)*(Real.log Y-Real.log y) + O*w*(1-Y/y) +
       (B+N)/B * (J/Y-m)*d ≤ a*d - N*d^2/(B*y) := by
  have l : 0 ≤ d*(Real.log Y-Real.log y) := by
    rw [e]
    rcases le_total y Y with i|i
    · exact mul_nonneg (mul_nonneg ho.le (sub_nonneg.mpr i))
        (sub_nonneg.mpr (Real.log_le_log hy i))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos ho.le (sub_nonpos.mpr i))
        (sub_nonpos.mpr (Real.log_le_log hz i))
  have eq : O*w*(1-Y/y) + (B+N)/B * (J/Y-m)*d =
      a*d - N*d^2/(B*y) - (B+N)*J*d^2/(B*O*y*Y) := by
    have H : h = (d-m*y+J)/B := (eq_div_iff hb.ne').mpr (by linarith)
    rw [g,H,e]
    field_simp
    ring
  have pos : 0 ≤ (B+N)*J*d^2/(B*O*y*Y) := by positivity
  linarith only [eq,pos,mul_nonneg hb.le l]

end Transfer
#print axioms Transfer.loss_deriv
#print axioms Transfer.loss_gap
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

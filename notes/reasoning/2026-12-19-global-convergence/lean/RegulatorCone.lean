import RegulatorRates
import NineCone

namespace GlobalEnvZ.Regulator
open Nine
noncomputable section

private theorem advance {x v b e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) (hb : e*b ≤ 1)
    (hv : -b*x ≤ v) : 0 ≤ x+e*v := by
  linarith only [mul_le_mul_of_nonneg_right hb hx,mul_le_mul_of_nonneg_left hv he]

variable {A B C D F I J K O G d g s δ L a z t h w c e : ℝ}

/-- One uniform step works on the entire lifted base cone. -/
theorem Test.cone (q : Test A B C D F I J K O G d g s δ)
    (hi : 0 ≤ I) (hj : 0 ≤ J) (hc : 0 ≤ C) (hb : 0 ≤ B) (hl : 0 ≤ L)
    (x : LiftedCone 2 (2-δ) g s a z t h w c) (he : 0 ≤ e)
    (ha : e*(A+L) ≤ 1) (hz : e*(B+C+2*J) ≤ 1) (ht : e*(D+F) ≤ 1)
    (hh : e*K ≤ 1) (hw : e*J ≤ 1) (hu : e*(I+G) ≤ 1) :
    LiftedCone 2 (2-δ) g s (a+e*(B*z-(A+L)*a+K*h)) (z+e*(A*a+D*t+J*c-(B+C)*z))
      (t+e*(C*z-(D+F)*t)) (h+e*(L*a-K*h)) (w+e*(O*h-J*c)) (c-e*((I+J)*c+G*(a+z+t+h+c))) := by
  obtain ⟨pa,pz,pt,ph,pw,pc,pr⟩ := x
  have ho := hj.trans q.old.jo
  have hd := mul_nonneg hc q.dp.le
  have hG : 0 ≤ G := by linarith only [hj,hd,q.capture]
  have small := mul_nonneg (sub_nonneg.mpr q.small.le) ph
  have px : 0 ≤ a+z+t+h := by linarith only [pa,pz,pt,small]
  have pl := mul_nonneg hl pa
  constructor
  · apply advance pa he ha
    linarith only [mul_nonneg hb pz,mul_le_mul_of_nonneg_right q.old.bind ph]
  · have hv : -(B+C+2*J)*(z+g*h) ≤ A*a+D*t+J*c-(B+C)*z+g*(L*a-K*h) := by
      have jd : 0 ≤ D-(2-δ)*J := by linarith only [q.jd,mul_nonneg q.dp.le hj]
      linarith only [mul_nonneg hj pc,mul_le_mul_of_nonneg_right q.supply pa,
        mul_nonneg jd pt,mul_le_mul_of_nonneg_right q.free ph,mul_nonneg q.old.gp.le pl,
        mul_nonneg (mul_nonneg (show 0 ≤ 2-δ by linarith [q.du]) hj) (mul_nonneg q.old.sp.le ph)]
    linarith only [advance pz he hz hv]
  · have hv : -(D+F)*(t+s*h) ≤ C*z-(D+F)*t+s*(L*a-K*h) := by
      linarith only [mul_nonneg hc pz,mul_le_mul_of_nonneg_right q.old.atp ph,
        mul_nonneg q.old.sp.le pl]
    linarith only [advance pt he ht hv]
  · exact advance ph he hh (by linarith only [pl])
  · apply advance pw he hw
    linarith only [mul_nonneg ho ph,mul_le_mul_of_nonneg_left pr hj]
  · have pf : 0 ≤ (1-δ)*(t+s*h) := mul_nonneg (sub_nonneg.mpr q.du.le) pt
    have ds := mul_nonneg q.dp.le (mul_nonneg q.old.sp.le ph)
    have ps : 0 ≤ a+z+t+h-δ*t := by linarith only [pa,pz,pf,ds,small]
    have ge : z ≤ a+z+t+h-δ*t := by
      linarith only [pa,pf,ds,small,mul_nonneg q.old.gp.le ph]
    have hcost : δ*C*z ≤ (G-2*J)*(a+z+t+h-δ*t) := by
      linarith only [mul_le_mul_of_nonneg_right q.capture ps,mul_le_mul_of_nonneg_left ge hd]
    have bound : 0 ≤ 1-e*(I+G-J) := by linarith only [hu,mul_nonneg he hj]
    linarith only [mul_nonneg bound pc,mul_le_mul_of_nonneg_left hcost he,
      mul_nonneg he (mul_nonneg hi (add_nonneg px ps)),
      congrArg (fun b : ℝ => e*b*t) q.cancel]
  · linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr pr),
      mul_nonneg he (mul_nonneg ho ph),mul_nonneg he (mul_nonneg hi pw),
      mul_nonneg he (mul_nonneg hG (add_nonneg px pw))]

#print axioms Test.cone
end
end GlobalEnvZ.Regulator

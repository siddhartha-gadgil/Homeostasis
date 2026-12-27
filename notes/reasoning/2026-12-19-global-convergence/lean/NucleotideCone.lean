import NucleotideBounds
import NineCone

namespace GlobalEnvZ.Nucleotide
open Nine
noncomputable section

private theorem advance {x v b e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) (hb : e*b ≤ 1)
    (hv : -b*x ≤ v) : 0 ≤ x+e*v := by
  linarith only [mul_le_mul_of_nonneg_right hb hx,mul_le_mul_of_nonneg_left hv he]

variable {A B C D F I J K O G b g s δ L a z t h w c e : ℝ}

/-- One uniform step works on the entire lifted base cone. -/
theorem Test.cone (q : Test A B C D F I J K O G b g s δ)
    (ho : 0 ≤ O) (hG : 0 ≤ G) (hi : 0 ≤ I) (hj : 0 ≤ J) (hc : 0 ≤ C) (hb : 0 ≤ B) (hl : 0 ≤ L)
    (x : LiftedCone b (b-δ) g s a z t h w c) (he : 0 ≤ e)
    (ha : e*(A+L) ≤ 1) (hz : e*(B+C+b*J) ≤ 1) (ht : e*(D+F) ≤ 1)
    (hh : e*K ≤ 1) (hw : e*J ≤ 1) (hu : e*(I+G+J) ≤ 1) :
    LiftedCone b (b-δ) g s (a+e*(B*z-(A+L)*a+K*h)) (z+e*(A*a+D*t+J*c-(B+C)*z))
      (t+e*(C*z-(D+F)*t)) (h+e*(L*a-K*h)) (w+e*(O*h-J*c)) (c-e*((I+J)*c+G*(a+z+t+h+c))) := by
  obtain ⟨pa,pz,pt,ph,pw,pc,pr⟩ := x
  have hu' : e*(I+G) ≤ 1 := by linarith only [hu,mul_nonneg he hj]
  have small := mul_nonneg (sub_nonneg.mpr q.small.le) ph
  have px : 0 ≤ a+z+t+h := by linarith only [pa,pz,pt,small]
  have pl := mul_nonneg hl pa
  constructor
  · apply advance pa he ha
    linarith only [mul_nonneg hb pz,mul_le_mul_of_nonneg_right q.bind ph]
  · have hv : -(B+C+b*J)*(z+g*h) ≤ A*a+D*t+J*c-(B+C)*z+g*(L*a-K*h) := by
      have jd : 0 ≤ D-(b-δ)*J := by linarith only [q.jd,mul_nonneg q.rp.le hj]
      linarith only [mul_nonneg hj pc,mul_le_mul_of_nonneg_right q.supply pa,
        mul_nonneg jd pt,mul_le_mul_of_nonneg_right q.free ph,mul_nonneg q.gp.le pl,
        mul_nonneg (mul_nonneg (show 0 ≤ b-δ by linarith [q.lt]) hj) (mul_nonneg q.sp.le ph)]
    linarith only [advance pz he hz hv]
  · have hv : -(D+F)*(t+s*h) ≤ C*z-(D+F)*t+s*(L*a-K*h) := by
      linarith only [mul_nonneg hc pz,mul_le_mul_of_nonneg_right q.atp ph,
        mul_nonneg q.sp.le pl]
    linarith only [advance pt he ht hv]
  · exact advance ph he hh (by linarith only [pl])
  · apply advance pw he hw
    linarith only [mul_nonneg ho ph,mul_le_mul_of_nonneg_left pr hj]
  · let R := b*I+(b-1)*(G-b*J)
    have ps : δ*C ≤ R := q.slack
    have pr0 := (mul_nonneg q.rp.le hc).trans ps
    have rt : 0 ≤ R+δ*(b*J-I-G) := by
      unfold R
      linarith only [q.tslack]
    have tilt : 0 ≤ R*(1-g-s)+δ*C*g-δ*(b*J-I-G)*s := by
      linarith only [mul_le_mul_of_nonneg_right ps (sub_nonneg.mpr q.small.le),
        mul_le_mul_of_nonneg_left q.tilt q.rp.le,
        mul_nonneg (mul_nonneg q.rp.le (add_nonneg hi hG)) q.sp.le]
    have lower : 0 ≤ R*(a+z+t+h)-δ*C*z+δ*(b*J-I-G)*t := by
      linarith only [mul_nonneg pr0 pa,mul_nonneg (sub_nonneg.mpr ps) pz,
        mul_nonneg rt pt,mul_nonneg tilt ph]
    have bound : 0 ≤ 1-e*(I+G+J-b*J) := by
      linarith only [hu,mul_nonneg he (mul_nonneg q.qp.le hj)]
    unfold R at lower
    linarith only [mul_nonneg bound pc,mul_nonneg he lower,
      congrArg (fun x : ℝ => e*x*t) q.cancel]
  · linarith only [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr pr),
      mul_nonneg he (mul_nonneg ho ph),mul_nonneg he (mul_nonneg hi pw),
      mul_nonneg he (mul_nonneg hG (add_nonneg px pw))]

#print axioms Test.cone
end
end GlobalEnvZ.Nucleotide

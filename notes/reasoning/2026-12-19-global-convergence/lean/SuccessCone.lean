import SuccessRates

namespace GlobalEnvZ.Success
noncomputable section

/-- The five base coefficients and two bounds on the complex coordinate. -/
structure Cone (δ g s a z t h w c : ℝ) : Prop where
  a0 : 0 ≤ a
  z0 : 0 ≤ z+g*h
  t0 : 0 ≤ t+s*h
  h0 : 0 ≤ h
  w0 : 0 ≤ w
  lower : 0 ≤ (1+δ)*(a+z+h)+t+c
  upper : c ≤ w

private theorem advance {x v b e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) (hb : e*b ≤ 1)
    (hv : -b*x ≤ v) : 0 ≤ x+e*v := by
  linarith only [mul_le_mul_of_nonneg_right hb hx,mul_le_mul_of_nonneg_left hv he]

variable {A B C D F U J K O d g s δ L a z t h w c e : ℝ}

/-- One uniform step works on the entire lifted base cone. -/
theorem Test.cone (q : Test A B C D F U J K O d g s δ)
    (hj : 0 ≤ J) (hc : 0 ≤ C) (hb : 0 ≤ B) (hl : 0 ≤ L)
    (x : Cone δ g s a z t h w c) (he : 0 ≤ e)
    (ha : e*(A+L) ≤ 1) (hz : e*(B+C+(1+δ)*J) ≤ 1) (ht : e*(D+F) ≤ 1)
    (hh : e*K ≤ 1) (hw : e*J ≤ 1) (hu : e*U ≤ 1) :
    Cone δ g s (a+e*(B*z-(A+L)*a+K*h)) (z+e*(A*a+D*t+J*c-(B+C)*z))
      (t+e*(C*z-(D+F)*t)) (h+e*(L*a-K*h)) (w+e*(O*h-J*c)) (c-e*((U+J)*c)) := by
  obtain ⟨pa,pz,pt,ph,pw,pc,pr⟩ := x
  have ho := hj.trans q.jo
  have hdj := mul_nonneg q.dp.le hj
  have hdc := mul_nonneg q.dp.le hc
  have hU : 0 ≤ U := by linarith only [hdj,hdc,q.lower]
  have pl := mul_nonneg hl pa
  constructor
  · apply advance pa he ha
    linarith only [mul_nonneg hb pz,mul_le_mul_of_nonneg_right q.bind ph]
  · have hv : -(B+C+(1+δ)*J)*(z+g*h) ≤ A*a+D*t+J*c-(B+C)*z+g*(L*a-K*h) := by
      linarith only [mul_nonneg hj pc,mul_le_mul_of_nonneg_right q.source pa,
        mul_nonneg (sub_nonneg.mpr (show J ≤ D by linarith only [q.jd,ho])) pt,mul_le_mul_of_nonneg_right q.free ph,
        mul_nonneg q.gp.le pl]
    linarith only [advance pz he hz hv]
  · have hv : -(D+F)*(t+s*h) ≤ C*z-(D+F)*t+s*(L*a-K*h) := by
      linarith only [mul_nonneg hc pz,mul_le_mul_of_nonneg_right q.atp ph,
        mul_nonneg q.sp.le pl]
    linarith only [advance pt he ht hv]
  · exact advance ph he hh (by linarith only [pl])
  · apply advance pw he hw
    linarith only [mul_nonneg ho ph,mul_le_mul_of_nonneg_left pr hj]
  · have rem : 0 ≤ (1+δ)*(a+z+h)+t := by
      have hp := mul_nonneg (sub_nonneg.mpr q.small.le) ph
      have hz' : 0 ≤ a+z+h := by linarith only [pa,pz,hp,mul_nonneg q.sp.le ph]
      linarith only [mul_nonneg q.dp.le hz',pa,pz,pt,hp]
    have ge : z ≤ (1+δ)*(a+z+h)+t := by
      have hs : s ≤ 1 := by linarith only [q.small,q.gp]
      have hz' : 0 ≤ a+z+h := by
        linarith only [pa,pz,mul_nonneg (sub_nonneg.mpr q.small.le) ph,mul_nonneg q.sp.le ph]
      linarith only [mul_nonneg q.dp.le hz',pa,pt,mul_nonneg (sub_nonneg.mpr hs) ph]
    have hv : -(U-δ*J)*((1+δ)*(a+z+h)+t+c) ≤ -(U-δ*J)*c-δ*C*z := by
      linarith only [mul_le_mul_of_nonneg_right q.lower rem,mul_le_mul_of_nonneg_left ge hdc]
    have bound : e*(U-δ*J) ≤ 1 := by linarith only [hu,mul_nonneg he hdj]
    linarith only [advance pc he bound hv,congrArg (fun b : ℝ => e*b*t) q.cancel]
  · have hv : -U*(w-c) ≤ O*h+U*c := by linarith only [mul_nonneg ho ph,mul_nonneg hU pw]
    linarith only [advance (sub_nonneg.mpr pr) he hu hv]

#print axioms Test.cone
end
end GlobalEnvZ.Success

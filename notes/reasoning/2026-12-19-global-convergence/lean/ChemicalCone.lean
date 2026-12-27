import SuccessCone

namespace GlobalEnvZ.Chemical
open Success
noncomputable section

variable {A B C D F U J K O d g s δ L a z t h w c e I v η : ℝ}

/-- Narrow the lower lift without changing the tilted ray. The first five
coordinates can then use the comparison cone at the old dissociation rate. -/
theorem cone (q : Test A B C D F U J K O d g s δ)
    (hj : 0 ≤ J) (hc : 0 ≤ C) (hb : 0 ≤ B) (hl : 0 ≤ L)
    (hi : 0 ≤ I) (hv : 0 ≤ v) (hη : 0 ≤ η) (hd : η ≤ δ)
    (cancel : η*(D+C) = F) (floor : η*(J+C) ≤ I+v)
    (x : Cone η g s a z t h w c) (he : 0 ≤ e)
    (ha : e*(A+L) ≤ 1) (hz : e*(B+C+(1+δ)*J) ≤ 1) (ht : e*(D+F) ≤ 1)
    (hh : e*K ≤ 1) (hw : e*J ≤ 1) (hu : e*U ≤ 1) (hi' : e*(I+v) ≤ 1) :
    Cone η g s (a+e*(B*z-(A+L)*a+K*h)) (z+e*(A*a+D*t+J*c-(B+C)*z))
      (t+e*(C*z-(D+F)*t)) (h+e*(L*a-K*h)) (w+e*(O*h-J*c))
      (c-e*((I+J)*c-v*(w-c))) := by
  have hp := mul_nonneg (sub_nonneg.mpr q.small.le) x.h0
  have hs : 0 ≤ a+z+h := by
    linarith only [x.a0,x.z0,hp,mul_nonneg q.sp.le x.h0]
  have old : Cone δ g s a z t h w c :=
    ⟨x.a0,x.z0,x.t0,x.h0,x.w0,by
      linarith only [x.lower,mul_le_mul_of_nonneg_right hd hs],x.upper⟩
  have y := q.cone hj hc hb hl old he ha hz ht hh hw hu
  refine ⟨y.a0,y.z0,y.t0,y.h0,y.w0,?_,?_⟩
  · let r := (1+η)*(a+z+h)+t
    have pr : 0 ≤ r := by
      unfold r
      linarith only [x.a0,x.z0,x.t0,hp,mul_nonneg hη hs]
    have ge : z+t ≤ r := by
      unfold r
      linarith only [x.a0,x.h0,mul_nonneg hη hs]
    have cost : η*C*(z+t) ≤ (I+v-η*J)*r :=
      (mul_le_mul_of_nonneg_left ge (mul_nonneg hη hc)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [floor]) pr)
    have bound : 0 ≤ 1-e*(I+v-η*J) := by
      linarith only [hi',mul_nonneg he (mul_nonneg hη hj)]
    unfold r at cost
    linarith only [mul_nonneg bound x.lower,mul_le_mul_of_nonneg_left cost he,
      mul_nonneg he (mul_nonneg hv x.w0),congrArg (fun f : ℝ => e*f*t) cancel]
  · linarith only [mul_nonneg (sub_nonneg.mpr hi') (sub_nonneg.mpr x.upper),
      mul_nonneg he (mul_nonneg (hj.trans q.jo) x.h0),mul_nonneg he (mul_nonneg hi x.w0)]

#print axioms cone
end
end GlobalEnvZ.Chemical

import NineRates

namespace GlobalEnvZ.Nine
open LeanTheory.CRN.Design
noncomputable section

/-- Two transfer comparisons suffice to bound equilibrium capture for all growth rates. -/
theorem scalar_capture {A B C D F J K O m L a z t c h : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D) (hf : 0 < F)
    (ho : 0 < O) (hk : O ≤ K) (hm : 0 ≤ m) (hp : 0 < a)
    (hn : 0 ≤ h) (hnc : 0 ≤ c) (hj : J ≤ A) (hflux : C*F ≤ B*O)
    (ez : B*z = (A+m)*a+m*h) (et : (D+F+m)*t = C*z)
    (ec : (O+m)*h ≤ J*c) (ef : (J+m)*c ≤ F*t)
    (el : L*a = (K+m)*h) : L ≤ cap A B C D F K O := by
  have hK := ho.trans_le hk
  have hi : (A+m)*(O+m)*h ≤ A*F*t := by
    linarith only [mul_le_mul_of_nonneg_left ec (add_pos_of_pos_of_nonneg ha hm).le,
      mul_le_mul_of_nonneg_left ef ha.le,mul_le_mul_of_nonneg_right hj (mul_nonneg hm hnc)]
  have hu : (A+m)*B*(D+F+m)*(O+m)*h ≤ A*C*F*((A+m)*a+m*h) := by
    linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ B*(D+F+m) by positivity),
      congrArg (fun q => A*F*B*q) et,congrArg (fun q => A*F*C*q) ez]
  have hv : B*(D+F)*O*(K+m)+K*m*(C*F) ≤ K*B*(D+F+m)*(O+m) := by
    linarith only [mul_le_mul_of_nonneg_left hflux (mul_nonneg hK.le hm),
      mul_le_mul_of_nonneg_left hk (show 0 ≤ B*(D+F)*m by positivity),
      show 0 ≤ K*B*m^2 by positivity]
  unfold cap
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (A+m)*a by positivity)
  linarith only [mul_le_mul_of_nonneg_left hu hK.le,
    mul_le_mul_of_nonneg_right hv (show 0 ≤ (A+m)*h by positivity),
    congrArg (fun q => (A+m)*B*(D+F)*O*q) el,
    show 0 ≤ m^2*K*C*F*h by positivity]

theorem capture {k : Fin 11 → ℝ} {m E R : ℝ} {x : Fin 8 → ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : Growth.PositiveSteady k m E R x)
    (hj : k 7 ≤ k 0) (hf : k 2*k 4 ≤ k 1*k 10) :
    k 8*x 6 ≤ cap (k 0) (k 1) (k 2) (k 3) (k 4) (k 9+k 10) (k 10) := by
  have e0 := hx.2 0
  have e2 := hx.2 2
  have e3 := hx.2 3
  have e5 := hx.2 5
  have e6 := hx.2 6
  have e7 := hx.2 7
  norm_num [envz_field] at e0 e2 e3 e5 e6 e7
  apply scalar_capture (z := x 1) (t := x 2) (hk 0) (hk 1) (hk 2) (hk 3) (hk 4)
    (hk 10) (by linarith [hk 9]) hm (hx.1 0) (hx.1 7).le (hx.1 5).le hj hf
  · linarith only [e0,e7]
  · linarith only [e2]
  · linarith only [e6,e7,mul_nonneg hm (hx.1 6).le]
  · linarith only [e3,e5,mul_nonneg hm (hx.1 3).le]
  · linarith only [e7]

#print axioms capture
end
end GlobalEnvZ.Nine

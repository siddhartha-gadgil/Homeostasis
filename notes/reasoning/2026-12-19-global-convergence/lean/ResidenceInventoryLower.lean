import ResidenceInventoryStock
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

/-- Upper comparison vector for any equilibrium at or below the target. -/
structure Trial (k : Fin 11 → ℝ) (m E R L c p t z u H : ℝ) : Prop where
  free : 0 < R-L-c
  donor : 0 ≤ p
  removal : k 8*L*k 1*E ≤ H*weightDen k m L
  stock : k 1*(k 9+k 10+m+k 8*L) ≤ u*(k 0*(k 9+k 10+m)+m*(k 9+k 10+m+k 8*L))
  flow : m*L+k 10*H ≤ k 7*c
  transfer : (k 6+k 7+m)*c ≤ k 5*(R-L-c)*p
  atp : (k 7+m)*c+m*p ≤ k 4*t
  capture : (k 3+k 4+m)*t ≤ k 2*z
  total : c+p+t+z+u*z ≤ E

theorem trial_lower (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {L c p t z u H : ℝ} (trial : Trial k m E R L c p t z u H) :
    L ≤ x 6+x 7 := by
  by_contra! low
  have y : x 6 ≤ L := by linarith [hx.1 7]
  obtain ⟨pos,ax,h⟩ := weighted_ratios hk hm.le hx y
  have total : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have r : x 4+x 5+x 6+x 7 = R := congrFun tx 1
  have v := add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1)
  have stock : x 0+x 7+x 1 ≤ E := by linarith [hx.1 2,hx.1 3,hx.1 5]
  have cap : x 7 ≤ H := by
    rw [div_le_div_iff₀ v pos] at h
    apply (mul_le_mul_iff_left₀ pos).mp
    have pl := (hx.1 6).trans_le y
    linarith only [h,trial.removal,mul_le_mul_of_nonneg_left stock
      (mul_pos (hk 1) (mul_pos (hk 8) pl)).le]
  have a := hx.2 2
  have b := hx.2 3
  have f := hx.2 5
  have d := hx.2 6
  have e := hx.2 7
  norm_num [envz_field] at a b f d e
  have cc : x 5 < c := by
    apply (mul_lt_mul_iff_right₀ (hk 7)).mp
    linarith only [d,e,trial.flow,mul_lt_mul_of_pos_left low hm,
      mul_le_mul_of_nonneg_left cap (hk 10).le]
  have rr : R-L-c < x 4 := by linarith only [cc,r,low]
  have pp : x 3 ≤ p := by
    apply (mul_le_mul_iff_right₀ (mul_pos (hk 5) (hx.1 4))).mp
    linarith only [f,trial.transfer,mul_lt_mul_of_pos_left cc (add_pos (add_pos (hk 6) (hk 7)) hm),
      mul_le_mul_of_nonneg_left rr.le (mul_nonneg (hk 5).le trial.donor)]
  have tt : x 2 ≤ t := by
    apply (mul_le_mul_iff_right₀ (hk 4)).mp
    linarith only [b,f,trial.atp,mul_lt_mul_of_pos_left cc (add_pos (hk 7) hm),
      mul_le_mul_of_nonneg_left pp hm.le]
  have zz : x 1 ≤ z := by
    apply (mul_le_mul_iff_right₀ (hk 2)).mp
    linarith only [a,trial.capture,mul_le_mul_of_nonneg_left tt (add_pos (add_pos (hk 3) (hk 4)) hm).le]
  let W := k 9+k 10+m
  let V := W+k 8*L
  let D := k 0*W+m*V
  have pw : 0 < W := add_pos (add_pos (hk 9) (hk 10)) hm
  have pv : 0 < V := add_pos pw (mul_pos (hk 8) ((hx.1 6).trans_le y))
  have pd : 0 < D := add_pos (mul_pos (hk 0) pw) (mul_pos hm pv)
  have lim : k 1*V ≤ u*D := trial.stock
  have xx : x 0+x 7 ≤ u*z := by
    rw [div_le_div_iff₀ v pos] at ax
    apply (mul_le_mul_iff_left₀ pd).mp
    have a' : (x 0+x 7)*D ≤ k 1*V*x 1 := by
      change (x 0+x 7)*((k 1+m)*V+k 0*W) ≤ k 1*V*(x 0+x 7+x 1) at ax
      unfold D
      linarith only [ax]
    linarith only [a',mul_le_mul_of_nonneg_left zz (mul_pos (hk 1) pv).le,
      mul_le_mul_of_nonneg_right lim ((hx.1 1).trans_le zz).le]
  linarith only [cc,pp,tt,zz,xx,trial.total,total]

#print axioms trial_lower
end
end GlobalEnvZ.Residence

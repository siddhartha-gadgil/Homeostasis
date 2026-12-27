import SuccessCost

/-! Signed lift corrections with the equilibrium term of transfer association. -/
namespace GlobalEnvZ.Chemical
open Nine Success
noncomputable section

theorem distribute {c w j q R : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w) (hj : 0 ≤ j)
    (hq : |q| ≤ R) (hcap : c ≤ w+j+R-max q 0) :
    ∃ i b z r : ℝ, 0 ≤ i ∧ i ≤ w ∧ 0 ≤ b ∧ b ≤ j ∧
      0 ≤ z ∧ z ≤ max (-q) 0 ∧ 0 ≤ r ∧ i+b+z+r = c ∧ |q|+r ≤ R := by
  have he : |q| = max q 0 + max (-q) 0 := by
    rcases le_total 0 q with h|h
    · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
    · rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add]
  have pay : max (max (-q) 0) (c-(w+j)) ≤ R-max q 0 := max_le (by linarith) (by linarith)
  obtain ⟨a,z,r,pa,ba,pz,bz,pr,eq,bd⟩ :=
    allocate (add_nonneg hw hj) (le_max_right _ _) hc pay
  refine ⟨min a w,a-min a w,z,r,le_min pa hw,min_le_right _ _,
    sub_nonneg.mpr (min_le_left _ _),?_,pz,bz,pr,by linarith,by linarith⟩
  rcases le_total a w with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

theorem top_lift {I J O v e l c f : ℝ}
    (hi : 0 ≤ I) (hj : 0 ≤ J) (hv : 0 ≤ v) (he : 0 ≤ e)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ O)
    (hl : O+J*c ≤ l) (hu : e*(I+J) ≤ 1) (hw : e*l ≤ 1) (hs : e*v ≤ 1) :
    let T := c-e*((I+J)*c-v*(1-c))
    let j := e*(l-O-J*c)
    let q := e*(J*c-f)
    ∃ i b z r : ℝ, 0 ≤ i ∧ i ≤ 1-e*l ∧ 0 ≤ b ∧ b ≤ j ∧
      0 ≤ z ∧ z ≤ max (-q) 0 ∧ 0 ≤ r ∧ i+b+z+r = T ∧
      (1-e*l)+j+|q|+r ≤ 1 := by
  have jc := mul_nonneg hj hc
  have hT : 0 ≤ c-e*((I+J)*c-v*(1-c)) := by
    linarith only [mul_le_mul_of_nonneg_right hu hc,
      mul_nonneg he (mul_nonneg hv (sub_nonneg.mpr hc'))]
  have ht : c-e*((I+J)*c-v*(1-c)) ≤ 1-e*(J*c) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hc'),
      mul_nonneg he (mul_nonneg hi hc)]
  have pj := mul_nonneg he (show 0 ≤ l-O-J*c by linarith)
  have hq : |e*(J*c-f)| ≤ e*(O+J*c) := by
    rw [abs_mul,abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) he
  have mq : max (e*(J*c-f)) 0 ≤ e*(J*c) :=
    max_le (mul_le_mul_of_nonneg_left (by linarith) he) (mul_nonneg he jc)
  obtain ⟨i,b,z,r,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉⟩ :=
    distribute hT (sub_nonneg.mpr hw) pj hq (by linarith only [ht,mq])
  exact ⟨i,b,z,r,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,by linarith only [a₉]⟩

#print axioms top_lift
end
end GlobalEnvZ.Chemical

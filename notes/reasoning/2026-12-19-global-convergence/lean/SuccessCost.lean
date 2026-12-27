import SuccessCorner

namespace GlobalEnvZ.Success
open Nine
noncomputable section

variable {A B C D F U J K O d g s δ L a z t c e : ℝ}

/-- The released mass pays for the signed correction and any missing complex.
This estimate allows every lift between the endpoints. -/
theorem Test.correction (h : Test A B C D F U J K O d g s δ)
    (hj : 0 ≤ J) (hf : 0 ≤ F) (hl : 0 ≤ L) (hl' : L ≤ cap A B C D F K O)
    (x : Trap d 1 a z t c) (he : 0 ≤ e) (hu : e*(U+J+K+L) ≤ 1) :
    let l := K+L*a
    let j := K-O+L*a-J*c
    let b := c*max 0 (O-U)
    let y := c-e*((U+J)*c+j*c+b)
    0 ≤ j ∧ 0 ≤ b ∧ 0 ≤ y ∧ y ≤ 1-e*l ∧ |J*c-F*t|+j+b ≤ l := by
  obtain ⟨pa,pz,pt,hm,ht,pc,p1⟩ := x
  rw [mul_one] at ht
  have ho := hj.trans h.jo
  have hft := mul_nonneg hf pt
  have ft := (mul_le_mul_of_nonneg_left ht hf).trans h.delivered
  have u := hft.trans ft
  have fo := (mul_le_of_le_one_right hf (ht.trans h.width.2.le)).trans h.transfer
  have jc := mul_nonneg hj pc
  have jc' := mul_le_of_le_one_right hj p1
  have la := mul_nonneg hl pa
  have la' := mul_le_of_le_one_right hl (show a ≤ 1 by linarith)
  have b0 := le_max_left (0 : ℝ) (O-U)
  have b1 := le_max_right (0 : ℝ) (O-U)
  have b2 : max 0 (O-U) ≤ O-F*t := max_le (by linarith) (by linarith)
  have b3 := (mul_le_of_le_one_left b0 p1).trans b2
  dsimp only
  refine ⟨by linarith [h.reserve],mul_nonneg pc b0,?_,?_,?_⟩
  · have bound : e*(U+J+(K-O+L*a-J*c)+max 0 (O-U)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith) he).trans hu
    linarith only [mul_le_mul_of_nonneg_right bound pc]
  · have bound : e*(K+L*a) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) he).trans hu
    have diff : 0 ≤ U+J-O-J*c+max 0 (O-U) := by linarith
    linarith only [mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr bound),
      mul_nonneg he (mul_nonneg pc diff)]
  · rcases le_total 0 (J*c-F*t) with hq|hq
    · rw [abs_of_nonneg hq]; linarith
    · rw [abs_of_nonpos hq]; linarith

/-- The paired simplex has enough weight to cover the entire complex shortfall. -/
theorem Test.paired (h : Test A B C D F U J K O d g s δ)
    (hj : 0 < J) (hf : 0 ≤ F) (hl : 0 ≤ L) (hl' : L ≤ cap A B C D F K O)
    (x : Trap d 1 a z t c) {a' z' t' : ℝ} (v : Simplex 1 a' z' t') :
    let l := K+L*(a-a')
    let ω := O+J*c
    let q := O+F*(t-t')
    ω ≤ l ∧ 0 ≤ q ∧ max q (c*(O-U)) ≤ (1+U/J)*ω := by
  obtain ⟨pa,pz,pt,hm,ht,pc,p1⟩ := x
  obtain ⟨va,vz,vt,vm⟩ := v
  rw [mul_one] at ht
  have ho := hj.le.trans h.jo
  have ft := (mul_le_mul_of_nonneg_left ht hf).trans h.delivered
  have u := (mul_nonneg hf pt).trans ft
  have jc := mul_nonneg hj.le pc
  have jc' := mul_le_of_le_one_right hj.le p1
  have la := mul_nonneg hl pa
  have la' := mul_le_of_le_one_right hl (show a' ≤ 1 by linarith)
  have ft' := mul_le_of_le_one_right hf (show t' ≤ 1 by linarith)
  have cost : O+U ≤ (1+U/J)*(O+J*c) := by
    linarith only [jc,div_mul_cancel₀ U hj.ne',
      mul_le_mul_of_nonneg_left (show J ≤ O+J*c by linarith [h.jo]) (div_nonneg u hj.le)]
  dsimp only
  refine ⟨by linarith [h.reserve],by linarith [h.transfer,mul_nonneg hf pt],?_⟩
  apply le_trans _ cost
  exact max_le (by linarith [mul_nonneg hf vt])
    (by linarith [mul_le_of_le_one_left ho p1,mul_nonneg pc u])

/-- Allocate a desired amount first to the mixture, then to the signed
z correction, then to the pure c direction. -/
theorem allocate {V Q y R : ℝ} (hv : 0 ≤ V) (hq : 0 ≤ Q) (hy : 0 ≤ y)
    (hr : max Q (y-V) ≤ R) :
    ∃ i j b : ℝ, 0 ≤ i ∧ i ≤ V ∧ 0 ≤ j ∧ j ≤ Q ∧ 0 ≤ b ∧
      i+j+b = y ∧ Q+b ≤ R := by
  obtain ⟨u,v⟩ := max_le_iff.mp hr
  by_cases h : y ≤ V
  · exact ⟨y,0,0,hy,h,le_rfl,hq,le_rfl,by ring,by linarith⟩
  by_cases g : y-V ≤ Q
  · exact ⟨V,y-V,0,hv,le_rfl,by linarith,g,le_rfl,by ring,by linarith⟩
  exact ⟨V,Q,y-V-Q,hv,le_rfl,hq,le_rfl,by linarith,by ring,by linarith⟩

#print axioms allocate
#print axioms Test.correction
#print axioms Test.paired
end
end GlobalEnvZ.Success

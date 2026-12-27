import NineCorner
import SuccessRates

namespace GlobalEnvZ.Success
open Nine
noncomputable section

variable {A B C D F U J K O d g s δ L a z t c e v : ℝ}

/-- Positive mass after an Euler step with an opposing free-EnvZ component v. -/
theorem Test.positive (h : Test A B C D F U J K O d g s δ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) (hf : 0 ≤ F)
    (hl : 0 ≤ L) (hl' : L ≤ cap A B C D F K O) (hv : 0 ≤ v)
    (x : Trap d 1 a z t c) (he : 0 ≤ e)
    (h₁ : e*(A+B+L) ≤ 1) (h₂ : e*(B+C) ≤ 1)
    (h₃ : e*(C+d*L+D+F) ≤ 1) :
    let l := K+L*(a-v)
    Trap d (1-e*l) (a+e*(B*z-A*a-l))
      (z+e*(A*a+D*t-(B+C)*z+F*t)) (t+e*(C*z-(D+F)*t)) 0 := by
  obtain ⟨ha0,hz0,ht0,hm,ht,_,_⟩ := x
  rw [mul_one] at ht
  have hp := h.width.1
  have hu := h.width.2
  have hft := mul_nonneg hf ht0
  have hv' := mul_nonneg he (mul_nonneg hl hv)
  dsimp only
  have hlim : e*(D+F) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left
    (by linarith [mul_nonneg hp.le hl] : D+F ≤ C+d*L+D+F) he) h₃
  constructor
  · have hw := h.inward.trans (mul_le_mul_of_nonneg_left (show 1-d ≤ z+a by linarith) hb)
    linarith only [mul_le_mul_of_nonneg_left hw he,hv',mul_le_mul_of_nonneg_right h₁ ha0]
  · linarith only [mul_le_mul_of_nonneg_right h₂ hz0,
      mul_nonneg he (mul_nonneg ha ha0),mul_nonneg he (mul_nonneg hd ht0),mul_nonneg he hft]
  · linarith only [mul_le_mul_of_nonneg_right hlim ht0,mul_nonneg he (mul_nonneg hc hz0)]
  · linarith only [hm]
  · let M := max C (d*L)
    have hm1 : M ≤ d*max (C/d) (cap A B C D F K O) := by
      apply max_le
      · exact (div_le_iff₀' hp).mp (le_max_left _ _)
      · exact mul_le_mul_of_nonneg_left (hl'.trans (le_max_right _ _)) hp.le
    have hm2 : M ≤ C+d*L := max_le (by linarith [mul_nonneg hp.le hl]) (by linarith)
    have hm3 : C*z+d*L*a ≤ d*(D+F-K)+(C+d*L)*(d-t) := by
      have heq : M*(a+z) = M*(1-t) := by rw [show a+z = 1-t by linarith]
      linarith only [heq,mul_le_mul_of_nonneg_left h.corner hp.le,
        mul_le_mul_of_nonneg_right hm1 (sub_nonneg.mpr hu.le),
        mul_le_mul_of_nonneg_right hm2 (sub_nonneg.mpr ht),
        mul_le_mul_of_nonneg_right (show C ≤ M from le_max_left _ _) hz0,
        mul_le_mul_of_nonneg_right (show d*L ≤ M from le_max_right _ _) ha0]
    linarith only [mul_le_mul_of_nonneg_left hm3 he,mul_nonneg hp.le hv',
      mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr ht)]
  · exact le_rfl
  · linarith only [mul_nonneg he (mul_nonneg hf ht0),hm,
      mul_le_mul_of_nonneg_right h₁ ha0,mul_le_mul_of_nonneg_right h₂ hz0,
      mul_le_mul_of_nonneg_right hlim ht0,hv',
      mul_le_mul_of_nonneg_left
        (h.inward.trans (mul_le_mul_of_nonneg_left (show 1-d ≤ z+a by linarith) hb)) he,
      mul_nonneg he (mul_nonneg ha ha0),mul_nonneg he (mul_nonneg hd ht0),
      mul_nonneg he (mul_nonneg hc hz0)]

structure Simplex (w a z t : ℝ) : Prop where
  a0 : 0 ≤ a
  z0 : 0 ≤ z
  t0 : 0 ≤ t
  mass : a+z+t = w

/-- The negative simplex permits either correction at the free nucleotide state. -/
theorem Test.negative (h : Test A B C D F U J K O d g s δ)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hf : 0 ≤ F)
    (x : Simplex 1 a z t) (he : 0 ≤ e)
    (h₁ : e*A ≤ 1) (h₂ : e*(B+C+O+J) ≤ 1) (h₃ : e*(D+F) ≤ 1)
    {r : ℝ} (hr : r ≤ O+J) :
    Simplex (1-e*r) (a+e*(B*z-A*a))
      (z+e*(A*a+D*t-(B+C)*z+F*t-r)) (t+e*(C*z-(D+F)*t)) := by
  obtain ⟨pa,pz,pt,hm⟩ := x
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₁ pa,mul_nonneg he (mul_nonneg hb pz)]
  · have b : r ≤ A*a+(O+J)*z+(D+F)*t := by
      linarith only [hr,congrArg (fun u : ℝ => (O+J)*u) hm,
        mul_le_mul_of_nonneg_right h.supply pa,mul_le_mul_of_nonneg_right h.jd pt,
        mul_nonneg hf pt]
    linarith only [mul_le_mul_of_nonneg_left b he,mul_le_mul_of_nonneg_right h₂ pz]
  · linarith only [mul_le_mul_of_nonneg_right h₃ pt,mul_nonneg he (mul_nonneg hc pz)]
  · linarith only [hm]

#print axioms Test.positive
#print axioms Test.negative
end
end GlobalEnvZ.Success

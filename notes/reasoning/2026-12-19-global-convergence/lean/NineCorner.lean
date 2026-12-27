import NineCapture

/-! # Uniform Euler bound for the trapezoid of the nine-ray construction -/

namespace GlobalEnvZ.Nine
noncomputable section

/-- Signed corrections fit within the removed mass for every lift. -/
theorem correction {J O K F L a t c : ℝ} (hj : 0 ≤ J) (hk : 2*J ≤ K)
    (ho : J ≤ O) (hn : O ≤ K) (hl : 0 ≤ L*a) (ht : 0 ≤ F*t) (hf : F*t ≤ O)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    |J*c-F*t| + |K-O+L*a-J*c| ≤ K+L*a := by
  have h1 := mul_nonneg hj hc
  have h2 := mul_le_of_le_one_right hj hc'
  rcases le_total 0 (J*c-F*t) with ha|ha <;>
    rcases le_total 0 (K-O+L*a-J*c) with hb|hb <;>
    first | rw [abs_of_nonneg ha,abs_of_nonneg hb]; linarith
          | rw [abs_of_nonneg ha,abs_of_nonpos hb]; linarith
          | rw [abs_of_nonpos ha,abs_of_nonneg hb]; linarith
          | rw [abs_of_nonpos ha,abs_of_nonpos hb]; linarith

structure Trap (d w a z t c : ℝ) : Prop where
  a0 : 0 ≤ a
  z0 : 0 ≤ z
  t0 : 0 ≤ t
  mass : a+z+t = w
  upper : t ≤ d*w
  c0 : 0 ≤ c
  c1 : c ≤ w

variable {A B C D F U J K O d g s L a z t c e : ℝ}

theorem Test.trap (h : Test A B C D F U J K O d g s)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) (hf : 0 ≤ F)
    (hj : 0 ≤ J) (hk : O ≤ K) (hl : 0 ≤ L) (hl' : L ≤ cap A B C D F K O)
    (x : Trap d 1 a z t c) (he : 0 ≤ e)
    (h₁ : e*(A+B+L) ≤ 1) (h₂ : e*(B+C) ≤ 1)
    (h₃ : e*(C+d*L+D+F) ≤ 1) (h₄ : e*(U+J+K+L) ≤ 1) :
    let l := K+L*a
    let q := J*c-F*t
    let j := K-O+L*a-J*c
    |q|+|j| ≤ l ∧
    Trap d (1-e*l) (a+e*(B*z-(A+L)*a-K))
      (z+e*(A*a+D*t+J*c-(B+C)*z-q)) (t+e*(C*z-(D+F)*t))
      (c-e*((U+J)*c+j*c)) := by
  obtain ⟨ha0,hz0,ht0,hm,ht,hc0,hc1⟩ := x
  rw [mul_one] at ht
  have hp := h.width.1
  have hu := h.width.2
  have ho := hj.trans h.jo
  have hn := ho.trans hk
  have hU := ho.trans h.uo
  have hla := mul_nonneg hl ha0
  have hla' := mul_le_of_le_one_right hl (show a ≤ 1 by linarith)
  have hJ := mul_le_of_le_one_right hj hc1
  have hJ' := mul_nonneg hj hc0
  have hft := mul_nonneg hf ht0
  have hft' := (mul_le_mul_of_nonneg_left ht hf).trans h.delivered
  dsimp only
  refine ⟨correction hj (by linarith [h.jk]) h.jo hk hla hft hft' hc0 hc1,?_⟩
  have hlim : e*(D+F) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left
    (by linarith [mul_nonneg hp.le hl] : D+F ≤ C+d*L+D+F) he) h₃
  constructor
  · have hw := h.inward.trans (mul_le_mul_of_nonneg_left (show 1-d ≤ z+a by linarith) hb)
    linarith only [mul_le_mul_of_nonneg_left hw he,mul_le_mul_of_nonneg_right h₁ ha0]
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
    linarith only [mul_le_mul_of_nonneg_left hm3 he,
      mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr ht)]
  · have hi : e*(U+J+(K-O+L*a-J*c)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith) he).trans h₄
    linarith only [mul_le_mul_of_nonneg_right hi hc0]
  · have hm' : e*(K+L*a) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) he).trans h₄
    have hw : 0 ≤ U+J-O-J*c := by linarith [h.uo]
    linarith only [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hm'),
      mul_nonneg he (mul_nonneg hc0 hw)]

#print axioms Test.trap
end
end GlobalEnvZ.Nine

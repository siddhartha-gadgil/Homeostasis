import ResidenceMargin
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section


theorem allowance {K N T W β r a e d c : ℝ}
    (hK : 0 < K) (hN : 0 ≤ N) (hT : 0 ≤ T) (hW : 0 ≤ W)
    (hc : 2 ≤ c) (hc' : c ≤ 2.4) (hb : 1 ≤ c*β)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hd : r ≤ d)
    (time : r*(T+W)+β*a = 1)
    (cost : e = max 0 ((K-N+r)/K-1))
    (test : d*(1-c*K*T) ≤ N+(2.4-c)*K ∨ 1 ≤ (2.4*K+N)*T) :
    a + e + 2*(r*W) ≤ 2.4 := by
  have budget (u : ℝ) (hu : c ≤ u) : a+2*(r*W) ≤ u*(1-r*T) := by
    have bp : 0 ≤ β := by
      by_contra! h
      linarith only [hb,mul_neg_of_pos_of_neg (show 0 < c by linarith) h]
    linarith only [congrArg (fun v => u*v) time,
      mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right hu bp)) ha,
      mul_le_mul_of_nonneg_right (hc.trans hu) (mul_nonneg hr hW)]
  rw [cost,← le_sub_iff_add_le,add_comm a,← le_sub_iff_add_le]
  apply max_le
  · linarith only [budget 2.4 hc',mul_nonneg hr hT]
  rw [sub_le_iff_le_add,div_le_iff₀ hK]
  rcases test with t|t
  · have h : r*(1-c*K*T) ≤ N+(2.4-c)*K := by
      rcases le_total 0 (1-c*K*T) with s|s
      · exact (mul_le_mul_of_nonneg_right hd s).trans t
      exact (mul_nonpos_of_nonneg_of_nonpos hr s).trans
        (add_nonneg hN (mul_nonneg (sub_nonneg.mpr hc') hK.le))
    linarith only [h,mul_le_mul_of_nonneg_left (budget c le_rfl) hK.le]
  have b := budget 2.4 hc'
  have bound : r*T ≤ 1 := by linarith only [b,ha,mul_nonneg hr hW]
  linarith only [mul_le_mul_of_nonneg_left t hr,mul_le_mul_of_nonneg_left b hK.le,
    mul_le_mul_of_nonneg_left bound hN]

#print axioms allowance
end
end GlobalEnvZ.Residence

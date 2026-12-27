import ResidenceGrowth
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section


theorem fraction_bound {z w U v : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hu : 0 < U) (hv : 0 ≤ v) (h : v ≤ w/2*U) (hz : z+1.125*w ≤ 2.125) :
    z ≤ 2.4 ∧ v/(U+v) ≤ 1/4*(2.4-z) := by
  refine ⟨by linarith, (div_le_iff₀ (by positivity : 0 < U+v)).mpr ?_⟩
  have hq : (3.725-1.125*w)*(w/2) ≤ 0.275+1.125*w := by
    linarith only [sq_nonneg (90*w-59)]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 3.725-1.125*w by linarith),
    mul_le_mul_of_nonneg_right hq hu.le,
    mul_le_mul_of_nonneg_right hz (add_nonneg hu.le hv)]

theorem interpolate {K N r T w P S a e F : ℝ} (hk : 0 < K) (hn : 0 ≤ N)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (time : r*T+w ≤ 1) (hf : 0 < F)
    (ht : 1 ≤ F*T) (ha : a ≤ P+r*S)
    (he : e = max 0 ((K-N+r)/K-1)) (hp : P ≤ 1)
    (hu : P+F*S+max 0 ((K-N+F)/K-1) ≤ 2.125) :
    a+e+1.125*w ≤ 2.125 := by
  let d := max 0 ((K-N+F)/K-1)
  have le : r ≤ F*(1-w) := by
    linarith only [mul_le_mul_of_nonneg_left ht hr,mul_le_mul_of_nonneg_left time hf.le]
  have wt : w ≤ 1 := by
    apply le_of_mul_le_mul_left _ hf
    linarith only [le,hr]
  have cost : F*e ≤ r*d := by
    rw [he,mul_max_of_nonneg _ _ hf.le,mul_zero]
    apply max_le (mul_nonneg hr (le_max_left _ _))
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) hr)
    apply le_of_mul_le_mul_right _ hk
    simp only [mul_assoc,sub_mul,div_mul_cancel₀ _ hk.ne']
    linarith only [mul_le_mul_of_nonneg_right (show r ≤ F by
      linarith only [le,mul_nonneg hf.le hw]) hn]
  apply le_of_mul_le_mul_left _ hf
  change P+F*S+d ≤ 2.125 at hu
  linarith only [cost,mul_le_mul_of_nonneg_left ha hf.le,
    mul_le_mul_of_nonneg_left hu hr,
    mul_le_mul_of_nonneg_left hp (show 0 ≤ F-r by linarith [mul_nonneg hf.le hw]),le]

#print axioms fraction_bound
#print axioms interpolate
end
end GlobalEnvZ.Residence

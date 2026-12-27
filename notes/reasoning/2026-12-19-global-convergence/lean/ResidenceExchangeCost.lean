import ResidenceWeightedRelease
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

/-- The same sensor fraction limits both terms of the potential. -/
theorem exchange_cost {a r γ d L T : ℝ} (hr : 0 ≤ r)
    (hc : 0 ≤ γ) (cap : γ ≤ 1/2) (link : γ*(a+r) ≤ a)
    (hl : 1 ≤ 2*L) (ht : L ≤ T) (h : 1+d ≤ 2*(L+T)) :
    γ*(a+d*r) ≤ L*a+T*r := by
  rcases le_total r a with small|large
  · linarith only [mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr small),
      mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr small),
      mul_le_mul_of_nonneg_right h (mul_nonneg hc hr),
      mul_le_mul_of_nonneg_right cap (mul_nonneg (show 0 ≤ L+T by linarith) hr)]
  have hs : 0 ≤ L+T-1 := by linarith
  have hi : γ*(r-a) ≤ (r-a)/2 := by linarith only [mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr large)]
  linarith only [mul_le_mul_of_nonneg_left link (show 0 ≤ L+T by linarith),
    mul_le_mul_of_nonneg_left hi hs,
    mul_le_mul_of_nonneg_right h (mul_nonneg hc hr),
    mul_le_mul_of_nonneg_right (show L-1 ≤ T by linarith) (sub_nonneg.mpr large)]

theorem exchange_link {a z r B A H K b X : ℝ}
    (ha : 0 < a) (hz : 0 < z) (hx : 0 < X)
    (hk : 0 < K) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (stock : A*a ≤ B*z) (complex : K*X ≤ (K+H)*a)
    (adp : r*(K+H) ≤ A*K*b) (pb : 0 < B) :
    X/(X+z)*(b+r/B) ≤ b := by
  have t : X*r ≤ B*z*b := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [mul_le_mul_of_nonneg_right complex hr,
      mul_le_mul_of_nonneg_right adp ha.le,
      mul_le_mul_of_nonneg_right stock (mul_nonneg hk.le hb)]
  field_simp
  linarith only [t]

#print axioms exchange_cost
#print axioms exchange_link
end
end GlobalEnvZ.Residence

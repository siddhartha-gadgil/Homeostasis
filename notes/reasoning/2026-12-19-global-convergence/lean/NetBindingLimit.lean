import NetBindingScale
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

def limitTime (k : Nine.Rates) (m R : ℝ) :=
  cycle k+exitRate k m/(k 5*R*k 7)

theorem scale_cap (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    {B t : ℝ} (ht : 1 ≤ t)
    (at_one : (1+m*boundCost k m R)*E ≤ m*deliveryTime k R*B)
    (at_inf : (1+m/k 7)*E ≤ m*limitTime k m R*B) :
    (1+m*boundCost (speedUp k m t) m R)*E ≤ m*deliveryTime (speedUp k m t) R*B := by
  have h : 0 < t := by linarith
  have b := hk 5
  have i := hk 6
  have j := hk 7
  have e : 0 < exitRate k m := add_pos (add_pos i j) hm
  have d : t*boundCost (speedUp k m t) m R = boundCost k m R+(t-1)/k 7 := by
    change t*((t*k 5*R+(k 6+(t-1)*exitRate k m))/
      (k 7*(t*k 5*R+(k 6+(t-1)*exitRate k m)+k 7+m))) = _
    rw [show t*k 5*R+(k 6+(t-1)*exitRate k m)+k 7+m = t*(k 5*R+k 6+k 7+m) by
      unfold exitRate; ring]
    unfold boundCost exitRate
    field_simp
    ring
  have l : t*deliveryTime (speedUp k m t) R = deliveryTime k R+(t-1)*limitTime k m R := by
    simp [deliveryTime,retryTime,limitTime,cycle,waitingTime,speedUp,exitRate]
    field_simp
    ring
  apply (mul_le_mul_iff_right₀ h).mp
  rw [show (t-1)/k 7 = (t-1)*(1/k 7) by ring] at d
  rw [show m/k 7 = m*(1/k 7) by ring] at at_inf
  linarith only [at_one,mul_le_mul_of_nonneg_left at_inf (sub_nonneg.mpr ht),
    congrArg (fun v => m*E*v) d,congrArg (fun v => m*B*v) l]

#print axioms scale_cap
end
end GlobalEnvZ.Crossing.Net

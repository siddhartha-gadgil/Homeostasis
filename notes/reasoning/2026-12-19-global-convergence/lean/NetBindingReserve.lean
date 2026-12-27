import NetBindingCap
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

theorem binding_reserve (st : Stationary k m μ) (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hr : 0 < R) {x : pool E R} (hx : x ∈ μ.support) :
    m*deliveryTime k R*(R-x.val 4) ≤ (1+m*boundCost k m R)*E := by
  have n : ∀ i, 0 ≤ x.val i := x.property.1
  have rx : x.val 4+x.val 5+x.val 6+x.val 7 = R := congrFun x.property.2 1
  let a := (k 3+k 4)/(k 2*k 4)+1/k 4
  have p2 := hk 2
  have p3 := hk 3
  have p4 := hk 4
  have pa : 0 < a := by unfold a; positivity
  have u : m*((a+waitingTime k R+retryTime k R)*(x.val 6+x.val 7)+
      a*(x.val 3+x.val 5)+(1/k 2)*x.val 2+waitingTime k R*x.val 5) ≤ E :=
    binding_time st hk hm hr hx
  change m*(a+waitingTime k R+retryTime k R)*(R-x.val 4) ≤ _
  rw [show R-x.val 4 = x.val 5+x.val 6+x.val 7 by linarith only [rx]]
  linarith only [u,mul_le_mul_of_nonneg_left (loaded_complex st hk hm hr hx) hm.le,
    mul_nonneg (mul_pos hm pa).le (n 3),mul_nonneg (mul_pos hm (one_div_pos.mpr p2)).le (n 2)]

theorem reserve_gain (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) :
    (1+m*boundCost k m R)*E/(m*deliveryTime k R) < (1+m/k 7)*E/(m*cycle k) := by
  obtain ⟨a,b⟩ := cost_small hk hm hr
  have pc : 0 < cycle k := by
    have := hk 2
    have := hk 3
    have := hk 4
    have := hk 7
    unfold cycle; positivity
  have j := hk 7
  apply lt_trans (b := (1+m/k 7)*E/(m*deliveryTime k R))
  · apply div_lt_div_of_pos_right _ (mul_pos hm (pc.trans b))
    apply mul_lt_mul_of_pos_right _ he
    rw [show m/k 7 = m*(1/k 7) by ring]
    linarith only [mul_lt_mul_of_pos_left a hm]
  exact div_lt_div_of_pos_left (by positivity) (mul_pos hm pc) (mul_lt_mul_of_pos_left b hm)

#print axioms binding_reserve
#print axioms reserve_gain
end
end GlobalEnvZ.Crossing.Net

import NetBindingTime
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

def boundCost (k : Nine.Rates) (m R : ℝ) :=
  (k 5*R+k 6)/(k 7*(k 5*R+k 6+k 7+m))

theorem cost_small (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R) :
    boundCost k m R < 1/k 7 ∧ cycle k < deliveryTime k R := by
  have t := hk 5
  have i := hk 6
  have j := hk 7
  constructor
  · unfold boundCost
    field_simp
    linarith
  have d : 0 < waitingTime k R := by unfold waitingTime; positivity
  have u : 1/k 7 < retryTime k R := by
    unfold retryTime
    exact div_lt_div_of_pos_right (lt_add_of_pos_right _ (mul_pos d i)) j
  unfold cycle deliveryTime
  linarith only [u,d]

theorem loaded_complex (st : Stationary k m μ) (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hr : 0 < R) {x : pool E R} (hx : x ∈ μ.support) :
    retryTime k R*x.val 5 ≤ boundCost k m R*E := by
  have t := hk 5
  have i := hk 6
  have j := hk 7
  have den : 0 < k 5*R+k 6+k 7+m := by positivity
  have h := barrier st (pick 5) (k 5*R*E/(k 5*R+k 6+k 7+m)) (by
    intro y hy l
    have n : ∀ a, 0 ≤ y a := hy.1
    have ty : y 4+y 5+y 6+y 7 = R := congrFun hy.2 1
    have te : y 0+y 1+y 2+y 3+y 5+y 7 = E := congrFun hy.2 0
    change _ < y 5 at l
    change velocity k m E R y 5 < 0
    norm_num [velocity,envz_field]
    linarith only [(div_lt_iff₀ den).mp l,mul_le_mul_of_nonneg_left
      (show y 4 ≤ R by linarith [n 5,n 6,n 7]) (mul_nonneg t.le (n 3)),
      mul_le_mul_of_nonneg_left (show y 3+y 5 ≤ E by linarith [n 0,n 1,n 2,n 7])
        (mul_pos t hr).le]) hx
  have pos : 0 < retryTime k R := by unfold retryTime waitingTime; positivity
  apply (mul_le_mul_of_nonneg_left h pos.le).trans
  apply le_of_eq
  unfold retryTime waitingTime boundCost
  field_simp

#print axioms cost_small
#print axioms loaded_complex
end
end GlobalEnvZ.Crossing.Net

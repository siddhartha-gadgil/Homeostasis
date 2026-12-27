import EqualGlobal
import DeliveryHigh

namespace GlobalEnvZ.Priced.Delivery
open Nine Set LeanTheory.CRN.Design
open Equal (rates)
noncomputable section

def loss (L : ℝ) := 2*max (L-1) 0

variable {L J m a z t h c : ℝ}

theorem output (hm : 0 ≤ m) (ha : 0 < a) (hh : 0 < h) (hc : 0 < c)
    (ez : z = (1+m)*a+m*h) (et : (2+m)*t = z)
    (ec : (1+m)*h ≤ J*c) (ef : (J+m)*c ≤ t) (el : L*a = (2+m)*h) :
    (J ≤ 2 → L ≤ 1) ∧ L ≤ 1+m/(2+2*m+m^2) := by
  have e : (2+m)*(1+m)*h+(2+m)*m*c ≤ (1+m)*a+m*h := by
    linarith only [ez,et,mul_le_mul_of_nonneg_left ec (by positivity : 0 ≤ 2+m),
      mul_le_mul_of_nonneg_left ef (by positivity : 0 ≤ 2+m)]
  constructor
  · intro hj
    have he : h ≤ (2+m)*c := by
      linarith only [ec,mul_nonneg hm hh.le,mul_le_mul_of_nonneg_right hj hc.le,mul_nonneg hm hc.le]
    apply le_of_mul_le_mul_right _ (show 0 < (1+m)*a by positivity)
    linarith only [e,mul_le_mul_of_nonneg_left he hm,congrArg (fun v => (1+m)*v) el]
  · rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ ha
    linarith only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2+m),
      congrArg (fun w => (2+2*m+m^2)*w) el,
      show 0 ≤ (2+m)^2*m*c by positivity]

variable {b I l E R : ℝ} {x : Species}

theorem capture_bound (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady (rates b I J l) m E R x) :
    (J ≤ 2 → l*x 6 ≤ 1) ∧ l*x 6 ≤ 1+m/(2+2*m+m^2) := by
  have e0 := hx.2 0
  have e2 := hx.2 2
  have e3 := hx.2 3
  have e5 := hx.2 5
  have e6 := hx.2 6
  have e7 := hx.2 7
  norm_num [rates,envz_field] at e0 e2 e3 e5 e6 e7
  apply output (z := x 1) (t := x 2) hm (hx.1 0) (hx.1 7) (hx.1 5)
  · linarith only [e0,e7]
  · linarith only [e2]
  · linarith only [e6,e7,mul_nonneg hm (hx.1 6).le]
  · linarith only [e3,e5,mul_nonneg hm (hx.1 3).le]
  · linarith only [e7]

theorem loss_lt (hm : 0 < m) (hl : L ≤ 1+m/(2+2*m+m^2)) : loss L < m := by
  have h : m/(2+2*m+m^2) < m/2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [sq_pos_of_pos hm,pow_pos hm 3]
  unfold loss
  rcases max_choice (L-1) 0 with e|e <;> rw [e] <;> linarith

#print axioms capture_bound
#print axioms loss_lt
end
end GlobalEnvZ.Priced.Delivery

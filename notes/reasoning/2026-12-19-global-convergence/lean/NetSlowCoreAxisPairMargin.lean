import NetSlowCoreAxisPairCollapse
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


open Critical.Copy
variable {ν δ : ℝ}

theorem pair_margin (hk : ∀ i, 0 < k i) (near : v 6 ≤ 2*Growth.Y k) (w : ExchangeWindow k W) (pv : 0 < ν) (small : ν ≤ 1)
    (h : 2*ν*W ≤ 1) (y : 4*ν*W^4 ≤ 1) (pd : 0 < d) (low : 16*d*W ≤ ν) :
    SensorMargin k v ν d := by
  have pw := zero_lt_one.trans_le w.unit
  have a := hk 9
  have b := hk 10
  have pk := hk 8
  have z : k 8*v 6 ≤ 2*W^4*(k 9+k 10) := by
    linarith only [mul_le_mul_of_nonneg_left near pk.le,setpoint_upper hk w]
  refine ⟨pv,small,pd,?_,?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ pw
    linarith only [low,small,w.oi,mul_pos pw a]
  · apply le_of_mul_le_mul_left _ pw
    linarith only [low,mul_le_mul_of_nonneg_right w.a pv.le]
  · apply le_of_mul_le_mul_left _ pw
    linarith only [low,small,w.fi]
  · linarith only [mul_le_mul_of_nonneg_right z pv.le,
      mul_le_mul_of_nonneg_right y (add_pos a b).le]
  linarith only [mul_le_mul_of_nonneg_left w.cd pv.le,mul_le_mul_of_nonneg_right h (hk 3).le]


theorem pair_gain (hk : ∀ i, 0 < k i) (w : ExchangeWindow k W) (o : k 10 ≤ W)
    (pb : 0 < B) (pq : 0 < q)
    (dose : k 8*E ≤ q*(k 9+k 10)) (near : |u 6-Growth.Y k| ≤ q*Growth.Y k) :
    k 8*Critical.β k*(|u 6-Growth.Y k| *(3*B)+E*(2+B)) ≤
      q*W*(W^4*(3*B)+(2+B)) := by
  have p := zero_lt_one.trans_le w.unit
  have b := (Critical.coeff hk).2.2.1
  have e : Critical.β k*(k 9+k 10) = k 10 := div_mul_cancel₀ _ (add_pos (hk 9) (hk 10)).ne'
  have a : k 8*Critical.β k*E ≤ q*W := by
    linarith only [mul_le_mul_of_nonneg_left dose b.le,congrArg (fun x => q*x) e,
      mul_le_mul_of_nonneg_left o pq.le]
  have f := passage_step (d := 1) hk w o le_rfl
  have t : k 8*Critical.β k * |u 6-Growth.Y k| ≤ q*W^5 := by
    linarith only [mul_le_mul_of_nonneg_left near (Critical.coeff hk).2.2.2.le,
      mul_le_mul_of_nonneg_left f pq.le]
  linarith only [mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ 2+B),
    mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ 3*B)]

#print axioms pair_margin
#print axioms pair_gain
end
end GlobalEnvZ.Crossing.Net.SlowCore

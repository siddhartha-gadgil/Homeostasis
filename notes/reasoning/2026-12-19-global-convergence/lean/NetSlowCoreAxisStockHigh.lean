import NetSlowCoreAxisStockOutput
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



theorem stock_high (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (cap : ∀ z ∈ S, mobile z ≤ Q) (hu : u ∈ S)
    (w : ExchangeWindow k P) (o : k 10 ≤ P) (pt : 0 < t)
    (dose : k 8*Q*(outputLimit P*passageSize P) ≤ t*(k 9+k 10)) :
    u 6 ≤ Growth.Y k+t*Growth.Y k := by
  have y := Growth.Y_pos hk
  have pp := zero_lt_one.trans_le w.unit
  have pb : 0 < passageSize P := by unfold passageSize; positivity
  have ly := (window_output hk w y.le
    (show Growth.Y k ≤ P*Growth.Y k by linarith only [mul_le_mul_of_nonneg_right w.unit y.le])).2
  have fac : Cut.factor k ≤ outputLimit P :=
    le_of_mul_le_mul_right (le_trans (le_add_of_nonneg_left y.le) ly) y
  have rev : k 9+k 10 ≤ passageSize P*(k 8*Growth.Y k) := setpoint_reverse hk w o
  apply (active hk he hm hs hw u hu).trans
  apply add_le_add_right
  have n := hs.nonneg u hu
  have non : 0 ≤ mobile u := by unfold mobile; linarith only [n 0,n 1,n 2,n 7]
  apply (mul_le_mul fac (cap u hu) non (by unfold outputLimit; positivity)).trans
  apply le_of_mul_le_mul_left _ (mul_pos pb (hk 8))
  linarith only [dose,mul_le_mul_of_nonneg_left rev pt.le]

theorem stock_floor (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P)
    (pt : 0 < t) (lt : t ≤ 1/2) (ta : t ≤ a/(2*P^4))
    (r : a*(k 9+k 10) ≤ k 8*R) (h : (1-t)*R ≤ v 6) :
    t*Growth.Y k ≤ v 6 := by
  have pp := zero_lt_one.trans_le w.unit
  have n := add_pos (hk 9) (hk 10)
  have l := (le_div_iff₀ (by positivity)).mp ta
  have b : 2*t*Growth.Y k ≤ R := by
    apply le_of_mul_le_mul_left _ (hk 8)
    linarith only [r,mul_le_mul_of_nonneg_right l n.le,
      mul_le_mul_of_nonneg_left (setpoint_upper hk w) pt.le]
  have hr : 0 ≤ R := le_trans (by have := Growth.Y_pos hk; positivity) b
  linarith only [b,h,mul_le_mul_of_nonneg_right lt hr]

#print axioms stock_high
#print axioms stock_floor
end
end GlobalEnvZ.Crossing.Net.SlowCore

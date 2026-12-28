import NetSlowCorePeakSupply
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


def stockSlope (k : Nine.Rates) :=
  let f := 1/k 10
  let d := 1/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  (f*(k 8*Growth.Y k)+(b+g+d+f+f*Cut.factor k)*(b+g+f))/min b f

theorem slope_seven (hk : ∀ i, 0 < k i) : stockSlope (seven k) = stockSlope k := by
  have h1 := hk 1
  have h3 := hk 3
  have h4 := hk 4
  have h8 := hk 8
  have h10 := hk 10
  have y : Growth.Y (seven k) = k 8*Growth.Y k := by
    simp [Growth.Y,envzACRValue,seven]
    field_simp
  simp only [stockSlope,y]
  simp [seven,Cut.factor,Sensor.ratio,Critical.β]

theorem slope_pos (hk : ∀ i, 0 < k i) : 0 < stockSlope k := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h8 := hk 8
  have h10 := hk 10
  have y := Growth.Y_pos hk
  have p := Cut.factor_pos hk
  unfold stockSlope
  dsimp only
  positivity

set_option maxHeartbeats 1000000 in
theorem stock_slope (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (hv : v ∈ pool E R) (ps : 0 ≤ s) (big : 1 ≤ k 8*inflow k m E v) :
    stockAt k m E s v ≤ stockSlope k*(inflow k m E v+s*stock v) := by
  let f := 1/k 10
  let d := 1/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h10 := hk 10
  have pf : 0 < f := by unfold f; positivity
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  have h8 := hk 8
  have y := Growth.Y_pos hk
  have p := Cut.factor_pos hk
  have n : ∀ i, 0 ≤ v i := hv.1
  have ns : 0 ≤ stock v := by unfold stock mobile; linarith only [n 0,n 1,n 2,n 6,n 7]
  have a : f*Growth.Y k ≤ f*(k 8*Growth.Y k)*(inflow k m E v+s*stock v) := by
    have t := mul_le_mul_of_nonneg_left big (mul_pos pf y).le
    linarith only [t,show 0 ≤ f*(k 8*Growth.Y k)*(s*stock v) by positivity]
  unfold stockAt stockSlope
  dsimp only
  conv_rhs => rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (lt_min pb pf).le
  unfold inflow at a ⊢
  linarith only [a,show 0 ≤ (b+g+d+f+f*Cut.factor k)*f*m*E by positivity]

#print axioms stock_slope

end
end GlobalEnvZ.Crossing.Net.SlowCore

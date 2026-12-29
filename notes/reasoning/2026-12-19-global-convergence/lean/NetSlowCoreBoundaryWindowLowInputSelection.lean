import NetSlowCoreBoundaryWindowLowInputCutoffs
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

variable {ε U : ℝ}

variable {r T σ q : ℝ}
variable (hk : ∀ i, 0 < k i) (rp : 0 < r) (z : RangeData k E R r T)
  (c : Cutoffs r T ε η σ L U s q) (low : input k ≤ q) (rel : input k ≤ q*k 5)

include hk rp z c low rel

omit rp z rel in
theorem cut_selection :
    min (k 2) (k 4) ≤ min (ε/100) η*(k 3+k 4) ∨ k 2 ≤ s := by
  by_cases h : min (k 2) (k 4) ≤ min (ε/100) η*(k 3+k 4)
  · exact Or.inl h
  right
  apply le_of_mul_le_mul_right _ (hk 4)
  have l := (div_le_iff₀ (add_pos (hk 3) (hk 4))).mp low
  linarith only [l,mul_lt_mul_of_pos_right c.hq16 (add_pos (hk 3) (hk 4)),
    mul_le_mul_of_nonneg_left ((le_of_not_ge h).trans (min_le_right _ _)) c.ps.le]

omit c in
theorem ratio_pair : ratio k ≤ q/r ∧ ratio k ≤ q/r*k 5 := by
  have h : ratio k*k 1 = input k := by
    have h1 := hk 1
    have h3 := hk 3
    have h4 := hk 4
    unfold ratio input
    field_simp
  have d := mul_le_mul_of_nonneg_left z.back.1 (Critical.coeff hk).1.le
  rw [div_mul_eq_mul_div]
  constructor <;> apply (le_div_iff₀ rp).mpr <;> linarith only [h,d,low,rel]

theorem uniform_gap : Gap k E R ε := by
  have e := c.pε
  have p := c.pη
  have sp := c.pσ
  have a := c.pL
  have u := c.pU
  have b := c.pq
  have w := c.ps
  have tp := rp.trans_le (z.sensor.1.trans z.sensor.2)
  have he := rp.trans_le z.sensor.1
  have hr := rp.trans_le z.reg.1
  have h0 := hk 0
  have h1 := hk 1
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h9 := hk 9
  have h10 := hk 10
  have qi : 0 < input k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
  have pair := ratio_pair hk rp z low rel
  have yt : Growth.Y k ≤ T := by linarith [z.gap,z.reg.2]
  refine ⟨e,c.hε0.le,?_,pair.1.trans c.hq0.le,?_,?_,?_⟩
  · linarith only [z.gap,c.hε1,mul_le_mul_of_nonneg_left yt e.le,
      mul_le_mul_of_nonneg_left z.sensor.2 e.le]
  · rw [identity_rate hk]
    calc
      _ ≤ q/r*T := mul_le_mul pair.1 z.adp.2 h0.le (by positivity)
      _ ≤ ε^2*r/800 := c.hq1.le
      _ ≤ _ := by gcongr; exact z.hydro.1
  · linarith only [low,c.hq2,mul_le_mul_of_nonneg_left z.transfer.1 e.le]
  linarith only [low,c.hq2,mul_le_mul_of_nonneg_left z.hydro.1 e.le]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.uniform_gap
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

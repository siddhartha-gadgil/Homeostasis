import NetSlowCoreBoundaryWindowLowInputPaths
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

set_option maxHeartbeats 2500000 in
theorem uniform_limits : TransferLimits k E R η σ ε U L := by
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
  refine ⟨c.hη0.le,pair.1.trans c.hq3.le,?_,?_,?_,c.hU1.le,?_,?_,?_,sp,c.hσ0.le,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [low,c.hq4,mul_le_mul_of_nonneg_left z.hydro.1 p.le]
  · unfold Margin
    calc
      _ ≤ 4000*η*(T+3*T) := by gcongr; exact z.release.2; exact z.hydro.2
      _ ≤ r := c.hη1.le
      _ ≤ _ := le_min z.release.1 z.hydro.1
  · linarith only [c.hU0,mul_le_mul_of_nonneg_left z.sensor.1 e.le]
  · calc
      _ ≤ q*T+2*T*U := by gcongr; exact z.sensor.2; exact z.offRate
      _ ≤ L*(ε*r/2) := c.hq7.le
      _ ≤ _ := by gcongr; exact z.sensor.1
  · rcases cut_selection hk c low with h|h
    · exact Or.inl (h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (add_pos (hk 3) (hk 4)).le))
    right
    constructor
    · linarith only [h,c.hs2,mul_le_mul_of_nonneg_left z.adp.1 p.le]
    linarith only [h,c.hs2,mul_le_mul_of_nonneg_left z.hydro.1 p.le]
  · calc
      _ ≤ 100*σ*T := by gcongr; exact z.back.2
      _ ≤ η*r := c.hσ1.le
      _ ≤ _ := by gcongr; exact z.adp.1
  · linarith only [low,c.hq5,mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (k 5)) a.le,
      mul_le_mul_of_nonneg_left z.transfer.1 sp.le]
  · calc
      _ ≤ (q*k 5+2*(k 5*L))*(T+T) := by
        gcongr
        · exact min_le_right _ _
        · exact z.offRate
        exact z.transfer.2
      _ ≤ σ*k 5*(ε*r/2)*r := by linarith only [mul_le_mul_of_nonneg_right c.hq6.le h5.le]
      _ ≤ _ := by gcongr; exact z.sensor.1; exact z.transfer.1
  · linarith only [low,c.hq8,z.back.1]
  · calc
      _ ≤ 2*q*T := by gcongr; exact z.adp.2
      _ ≤ η*r*r := c.hq9.le
      _ ≤ _ := by gcongr; exact z.back.1; exact z.hydro.1
  · linarith only [low,c.hq10,mul_le_mul_of_nonneg_left z.back.1 p.le]
  · calc
      _ ≤ 4*q*T := by gcongr; exact z.sensor.2
      _ ≤ r*U := c.hq11.le
      _ ≤ _ := by gcongr; exact z.transfer.1
  calc
    _ ≤ 40*(q*k 5)*(T+T) := by gcongr; exact z.offRate; exact z.transfer.2
    _ ≤ ε^2*k 5*r*U := by linarith only [mul_le_mul_of_nonneg_right c.hq12.le h5.le]
    _ ≤ _ := by gcongr; exact z.transfer.1

omit hk rp z c low rel in
theorem uniform_supply {r T : ℝ} (rp : 0 < r) :
    ∃ q > 0, ∀ (k : Nine.Rates) E R, (∀ i, 0 < k i) → RangeData k E R r T →
      input k ≤ q → input k ≤ q*k 5 →
      ∀ m, 0 ≤ m → Cut.ClassGlobal k m E R := by
  obtain ⟨ε,η,σ,L,U,s,q,c⟩ := cutoffs (T:=T) rp
  refine ⟨q,c.pq,?_⟩
  intro k E R hk z low rel m hm
  exact transfer_global hk hm (rp.trans_le z.sensor.1) c.pη
    (uniform_gap hk rp z c low rel) (uniform_paths hk rp z c low rel)
    (uniform_limits hk rp z c low rel)

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.uniform_supply
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

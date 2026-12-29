import NetSlowCoreBoundaryWindowLowInputSelection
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
theorem uniform_paths : Paths k E R ε := by
  rcases cut_selection hk c low with sel|sm
  · left
    linarith only [sel,mul_le_mul_of_nonneg_right (min_le_left (ε/100) η)
      (add_pos (hk 3) (hk 4)).le]
  right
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
  have g := uniform_gap hk rp z c low rel
  have pair := ratio_pair hk rp z low rel
  have y := Growth.Y_pos hk
  have bound : 20000*ratio k*k 0 ≤ ε^2*k 7 := by
    calc
      _ ≤ 20000*(q/r)*T := by gcongr; exact pair.1; exact z.adp.2
      _ ≤ ε^2*r := c.hq13.le
      _ ≤ _ := by gcongr; exact z.transfer.1
  have loss : 400000*ratio k*k 0*(k 6+k 7) ≤ ε^3*k 7*k 5*E := by
    calc
      _ ≤ 400000*(q/r*k 5)*T*(T+T) := by
        gcongr
        · exact pair.2
        · exact z.adp.2
        · exact z.offRate
        exact z.transfer.2
      _ ≤ ε^3*r*k 5*r := by linarith only [mul_le_mul_of_nonneg_right c.hq14.le h5.le]
      _ ≤ _ := by gcongr; exact z.transfer.1; exact z.sensor.1
  have cap : 200*k 2 ≤ ε*k 0 := by
    linarith only [sm,c.hs0,mul_le_mul_of_nonneg_left z.adp.1 e.le]
  rcases le_or_gt (100*k 8*R) (ε*(k 9+k 10)) with h|h
  · left
    exact ⟨e,g.one,by linarith only [g.room,mul_pos e y],g.gain,
      by linarith only [cap,hk 2],h,bound,loss⟩
  right
  refine ⟨e,g.one,?_,g.gain,cap,?_,by rw [← identity_rate hk]; exact g.drain,bound,loss⟩
  · have d : β k*(k 9+k 10) = k 10 := div_mul_cancel₀ _ (add_pos h9 h10).ne'
    have x : ε*k 10*Growth.Y k ≤ 100*R*(ratio k*k 0) := by
      linarith only [mul_le_mul_of_nonneg_right h.le (mul_pos (Critical.coeff hk).2.2.1 y).le,
        congrArg (fun t => ε*t*Growth.Y k) d,congrArg (fun t => R*t) (identity_rate hk)]
    have t : 20400*(ratio k*k 0) ≤ ε^2*k 10 := by
      linarith only [c.hq15,mul_le_mul pair.1 z.adp.2 h0.le (div_pos b rp).le,
        mul_le_mul_of_nonneg_left z.hydro.1 (sq_nonneg ε)]
    have j : 204*Growth.Y k ≤ ε*R := by
      apply le_of_mul_le_mul_left _ (mul_pos e h10)
      linarith only [x,mul_le_mul_of_nonneg_left t hr.le]
    have v : 2*ε*E ≤ R := by
      linarith only [c.hε2,z.reg.1,mul_le_mul_of_nonneg_left z.sensor.2 e.le]
    linarith only [j,mul_le_mul_of_nonneg_left v e.le]
  calc
    _ ≤ 200*s*(T+T) := by gcongr; exact z.reg.2; exact z.sensor.2
    _ ≤ ε*r*r := c.hs1.le
    _ ≤ _ := by gcongr; exact z.sensor.1; exact z.hydro.1

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.uniform_paths
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

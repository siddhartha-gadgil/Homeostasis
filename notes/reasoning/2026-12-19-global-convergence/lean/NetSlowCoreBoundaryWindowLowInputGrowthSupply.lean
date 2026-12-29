import NetSlowCoreBoundaryWindowLowInputGrowthTest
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

theorem growth_supply (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (test : 5*feed k m*(k 0+m+k 1)*(k 9+k 10+m) ≤ m*k 1*(k 10+m)) :
    Cut.ClassGlobal k m E R := by
  have f : 0 < feed k m := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (add_pos (hk 3) (hk 4)) hm)
  have b : m^2+k 1*(k 10+m) ≤ (k 0+m+k 1)*(k 9+k 10+m) := by
    linarith only [mul_pos (hk 0) (add_pos (add_pos (hk 9) (hk 10)) hm),
      mul_pos hm (add_pos (hk 9) (hk 10)),mul_pos (hk 1) (hk 9)]
  have p := mul_pos f (sq_pos_of_pos hm)
  have g := mul_le_mul_of_nonneg_left b f.le
  have h := mul_pos f (mul_pos (hk 1) (add_pos (hk 10) hm))
  apply growth_test hk hm he hr
  · apply lt_of_mul_lt_mul_left _ hm.le
    unfold spareExit
    linarith only [g,test,p,h]
  unfold spareExit
  linarith only [g,test,p,mul_pos hm (sq_pos_of_pos f)]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.growth_supply
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

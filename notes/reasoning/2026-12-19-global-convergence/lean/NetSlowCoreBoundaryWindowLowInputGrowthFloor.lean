import NetSlowCoreBoundaryWindowLowInputGrowthSupply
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

theorem growth_floor (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (slow : 10*input k*(k 9+k 10) ≤ k 1*k 10)
    (floor : 10*input k*(k 0+k 1)*(k 9+k 10) ≤ m*k 1*k 10) :
    Cut.ClassGlobal k m E R := by
  have a := add_pos (hk 3) (hk 4)
  have f : feed k m ≤ input k := by
    unfold feed input
    exact div_le_div_of_nonneg_left (mul_pos (hk 2) (hk 4)).le a (by linarith)
  have p : 0 < input k := div_pos (mul_pos (hk 2) (hk 4)) a
  have t := add_pos (add_pos (hk 0) hm) (hk 1)
  have n := add_pos (add_pos (hk 9) (hk 10)) hm
  have l : 5*input k*(k 0+m+k 1)*(k 9+k 10) ≤ m*k 1*k 10 := by
    linarith only [floor,mul_le_mul_of_nonneg_left slow hm.le]
  apply growth_supply hk hm he hr
  apply le_of_mul_le_mul_right _ (hk 10)
  linarith only [mul_le_mul_of_nonneg_right f (mul_pos (mul_pos t n) (hk 10)).le,
    mul_le_mul_of_nonneg_right l (add_pos (hk 10) hm).le,
    mul_pos (mul_pos p t) (mul_pos (hk 9) hm)]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.growth_floor
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

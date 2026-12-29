import NetSlowCoreBoundaryWindowLowInputSupplyTime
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

open AllCapture
variable {ε U c T P : ℝ}


theorem supply_high (w : Clock k P T) (hm : 0 < m) (hn : 0 < η)
    (slow : 1000*T*η ≤ 1) (high : 8*η ≤ m) (load : input k ≤ 50*k 1) :
    (9*m*k 1+supplyCost k m*(8*k 0+9*m))*η ≤ m*k 1*(k 10+m) := by
  obtain ⟨o,_,j,l⟩ := supply_time w hm hn slow high
  have ip : 0 < input k := div_pos (mul_pos (w.pos 2) (w.pos 4)) (add_pos (w.pos 3) (w.pos 4))
  have id : k 0*P*input k = k 1 := by
    rw [w.adp,mul_assoc,one_div_mul_cancel ip.ne',mul_one]
  have a : 1000*(k 0*input k) ≤ k 1*k 10 := by
    linarith only [mul_le_mul_of_nonneg_right w.exit (mul_pos (w.pos 0) ip).le,
      congrArg (fun x => x*k 10) id]
  have b := mul_pos hm (w.pos 1)
  linarith only [mul_le_mul_of_nonneg_left l (w.pos 0).le,
    mul_le_mul_of_nonneg_right a hm.le,mul_le_mul_of_nonneg_right j hm.le,
    mul_le_mul_of_nonneg_right load (mul_pos hm hn).le,
    mul_le_mul_of_nonneg_right load (mul_pos hm hm).le,
    mul_le_mul_of_nonneg_right o b.le,mul_pos b (w.pos 10),mul_pos b hm]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.supply_high
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

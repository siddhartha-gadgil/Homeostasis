import NetSlowCoreBoundaryWindowLowInputWeightedCore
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


theorem weighted_high (w : WeightedClock k E R P T H) (hm : 0 < m)
    (high : 8*SlowCore.speed k E R ≤ m) : Cut.ClassGlobal k m E R := by
  apply directed_global w.pos w.he w.hr hm high
  left
  let η := SlowCore.speed k E R
  have hn : 0 < η := speed_pos w.pos w.he w.hr
  obtain ⟨o,_,_,l⟩ := supply_time w.toClock hm hn w.base high
  have p := one_pos.trans_le w.unit
  obtain ⟨oh,_,jh⟩ := supply_time_bound w.toClock hm (mul_pos hn p)
    (by rw [← mul_assoc]; exact w.slow)
  have load : input k ≤ H*k 1 := by
    rw [← w.toClock.exchange.1]
    exact mul_le_mul_of_nonneg_right w.ratio (w.pos 1).le
  have j : supplyCost k m*η ≤ k 1*(η*H)+m*k 1/500 := by
    apply le_of_mul_le_mul_right _ p
    linarith only [jh,mul_le_mul_of_nonneg_left load (mul_pos hn p).le,
      mul_le_mul_of_nonneg_left load hm.le]
  have ip : 0 < input k := div_pos (mul_pos (w.pos 2) (w.pos 4)) (add_pos (w.pos 3) (w.pos 4))
  have id : k 0*P*input k = k 1 := by
    rw [w.toClock.adp,mul_assoc,one_div_mul_cancel ip.ne',mul_one]
  have a : 1000*(k 0*input k) ≤ k 1*k 10 := by
    linarith only [mul_le_mul_of_nonneg_right w.exit (mul_pos (w.pos 0) ip).le,
      congrArg (fun x => x*k 10) id]
  have b := mul_pos hm (w.pos 1)
  linarith only [mul_le_mul_of_nonneg_left l (w.pos 0).le,
    mul_le_mul_of_nonneg_right a hm.le,mul_le_mul_of_nonneg_right j hm.le,
    mul_le_mul_of_nonneg_right oh b.le,mul_le_mul_of_nonneg_right o b.le,
    mul_pos b (w.pos 10),mul_pos b hm]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.weighted_high
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

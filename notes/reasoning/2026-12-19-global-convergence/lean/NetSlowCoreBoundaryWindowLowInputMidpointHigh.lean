import NetSlowCoreBoundaryWindowLowInputMidpointCost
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


set_option maxHeartbeats 2000000 in
theorem midpoint_high (w : Residence k P T) (hm : 0 < m) (hn : 0 < η)
    (slow : 1000*magnify k*(T+1/k 10)*η ≤ 1)
    (time : 100*T*H*η ≤ 1) (delay : 16 ≤ H*P*k 10) (high : H*η ≤ m) :
    (9*m*k 1+supplyCost k m*(8*k 0+9*m))*η ≤ m*k 1*(k 10+m) := by
  obtain ⟨cost,q,id⟩ := midpoint_cost w hm
  have gp := one_pos.trans_le (magnify_one w.pos)
  have p := w.pos 10
  have a := w.pos 0
  have b := w.pos 1
  have o : 1000*magnify k*η ≤ k 10 := by
    have j : 1000*magnify k*(1/k 10)*η ≤ 1 := by
      linarith only [slow,mul_pos (mul_pos gp w.pt) hn]
    field_simp at j
    linarith only [j]
  have t : 1000*magnify k*T*η ≤ 1 := by
    linarith only [slow,mul_pos (mul_pos gp (one_div_pos.mpr p)) hn]
  have g : 1000*η ≤ k 10 := by
    linarith only [o,mul_le_mul_of_nonneg_right (magnify_one w.pos) hn.le]
  have lo : 16*η ≤ m*P*k 10 := by
    linarith only [mul_le_mul_of_nonneg_right delay hn.le,
      mul_le_mul_of_nonneg_right high (mul_pos w.pp p).le]
  have mid : 1600*T*η ≤ P*k 10 := by
    linarith only [mul_le_mul_of_nonneg_right time (mul_pos w.pp p).le,
      mul_le_mul_of_nonneg_right delay (mul_pos w.pt hn).le]
  have first : 16*k 0*input k*η ≤ m*k 1*k 10 := by
    have ip : 0 < input k := div_pos (mul_pos (w.pos 2) (w.pos 4)) (add_pos (w.pos 3) (w.pos 4))
    linarith only [mul_le_mul_of_nonneg_right lo (mul_pos a ip).le,congrArg (fun x => m*x*k 10) id]
  have second : 1600*k 0*input k*T*η ≤ k 1*k 10 := by
    have ip : 0 < input k := div_pos (mul_pos (w.pos 2) (w.pos 4)) (add_pos (w.pos 3) (w.pos 4))
    linarith only [mul_le_mul_of_nonneg_right mid (mul_pos a ip).le,congrArg (fun x => x*k 10) id]
  have f := cost.trans (mul_le_mul_of_nonneg_right q (add_pos one_pos (mul_pos hm w.pt)).le)
  linarith only [first,mul_le_mul_of_nonneg_right second hm.le,
    mul_le_mul_of_nonneg_right cost (mul_pos a hn).le,mul_le_mul_of_nonneg_right f (mul_pos hm hn).le,
    mul_le_mul_of_nonneg_right t (mul_pos (mul_pos hm hm) b).le,
    mul_le_mul_of_nonneg_right g (mul_pos hm b).le,mul_le_mul_of_nonneg_right o (mul_pos hm b).le,
    mul_pos (mul_pos hm b) p,mul_pos (mul_pos hm hm) b]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.midpoint_high
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

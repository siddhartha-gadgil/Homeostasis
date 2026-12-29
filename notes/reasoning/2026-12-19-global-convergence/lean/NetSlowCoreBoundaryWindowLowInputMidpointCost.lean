import NetSlowCoreBoundaryWindowLowInputMidpointLocal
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


theorem midpoint_cost (w : Residence k P T) (hm : 0 < m) :
    supplyCost k m ≤ input k*(1+m*T) ∧ input k ≤ magnify k*k 1 ∧ k 0*P*input k = k 1 := by
  have d := add_pos (w.pos 3) (w.pos 4)
  have f := w.pos 4
  have ip : 0 < input k := div_pos (mul_pos (w.pos 2) f) d
  have t : k 4*supplyCost k m ≤ k 4*m+(k 4+m)*input k := by
    have q : feed k m ≤ input k := div_le_div_of_nonneg_left (mul_pos (w.pos 2) f).le d
      (by linarith only [hm])
    have h : k 4*supplyCost k m = k 4*m+(k 4+m)*feed k m := by
      unfold supplyCost feed
      ring
    rw [h]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left q (add_pos f hm).le)
  refine ⟨?_,?_,?_⟩
  · have b : 1+input k*(1/k 4) ≤ input k*T := by
      linarith only [congrArg (fun x => input k*x) w.total,mul_one_div_cancel ip.ne',mul_pos ip w.pp]
    apply le_of_mul_le_mul_left _ f
    linarith only [t,mul_le_mul_of_nonneg_left b (mul_pos f hm).le,
      congrArg (fun x => x*m*input k) (mul_one_div_cancel f.ne')]
  · have q : Sensor.ratio k*k 1 = input k := by
      have h := w.pos 1
      unfold Sensor.ratio input
      field_simp
    unfold magnify Cut.factor
    linarith only [q,w.pos 1,mul_pos (Critical.coeff w.pos).2.2.1 (w.pos 1)]
  rw [w.adp,mul_assoc,one_div_mul_cancel ip.ne',mul_one]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.midpoint_cost
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

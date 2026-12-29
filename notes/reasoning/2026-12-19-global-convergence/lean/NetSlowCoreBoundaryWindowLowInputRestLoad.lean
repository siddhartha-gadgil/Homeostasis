import NetSlowCoreBoundaryWindowLowInputRestLarge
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

set_option maxHeartbeats 1400000 in
theorem rest_load (w : Rest k E R P T L M S v) (small : v 0 ≤ 8*(P*L))
    (hu : u ∈ S) : u 7 ≤ M/50 := by
  let f := 1/k 10
  let b := delayT k
  let g := delayZ k
  let d := delayA k
  obtain ⟨pd,pg,pb⟩ := delay_pos w.pos
  have pf : 0 < f := one_div_pos.mpr (w.pos 10)
  have hd : k 0*d = 1 := mul_one_div_cancel (w.pos 0).ne'
  have hg : k 2*g = 1+k 1*d := mul_div_cancel₀ _ (w.pos 2).ne'
  have hb : k 4*b = 1+k 3*g := mul_div_cancel₀ _ (w.pos 4).ne'
  have hf : k 10*f = 1 := mul_one_div_cancel (w.pos 10).ne'
  have tt : T = b+g := w.delay
  have fl : f ≤ T/1000 := by linarith only [w.bounds.1,w.bounds.2,show f = 1/k 10 from rfl]
  obtain ⟨z,hz,le,eq⟩ := maximum w.core hu b g d f f
  rw [adjustable_balance hd hg hb,hf] at eq
  have l : k 7*v 5 ≤ 8*L := by
    apply le_of_mul_le_mul_left _ w.pp
    linarith only [small,(rest_gain w).1]
  have j : k 7*z 5 ≤ 9*L := by
    have h := w.flux z hz
    simp only [Pi.sub_apply] at h
    linarith only [abs_le.mp h,l]
  have a : mobile z ≤ M/60 := by
    linarith only [eq,mul_le_mul_of_nonneg_left j (add_pos (add_pos pb pg) pf).le,
      mul_le_mul_of_nonneg_right fl w.ln,w.slow,w.mn,congrArg (fun x => x*L) tt]
  have n := w.core.nonneg _ hu
  have low : (b+g+d+f)*u 7 ≤ read b g d f u := by
    unfold read
    linarith only [mul_nonneg (add_pos (add_pos pb pg) pd).le (n 0),
      mul_nonneg (add_pos pb pg).le (n 1),mul_nonneg pb.le (n 2)]
  have high := (mobile_bounds pb pg pd pf (w.core.nonneg _ hz)).2
  have pos : 0 < b+g+d+f := add_pos (add_pos (add_pos pb pg) pd) pf
  have y : z 6-u 6 ≤ 2*M := by linarith only [abs_le.mp (w.out _ hu),abs_le.mp (w.out _ hz)]
  have r : 1000*f ≤ b+g+d+f := by
    change 0 < d at pd
    linarith only [tt,fl,pd,pf]
  unfold loadX at le
  apply le_of_mul_le_mul_left _ pos
  linarith only [le,low,high,mul_le_mul_of_nonneg_left a pos.le,
    mul_le_mul_of_nonneg_left y pf.le,mul_le_mul_of_nonneg_right r w.mn,mul_nonneg pf.le w.mn]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.rest_load
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

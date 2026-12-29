import NetSlowCoreBoundaryWindowLowInputRangeSupply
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
theorem range_load (w : Excursion k m E R P T L S v) (ph : 1 ≤ H)
    (small : k 7*v 5+m*E ≤ 10*H*L)
    (hu : u ∈ S) : ∃ z ∈ S, mobile z ≤ 11*(T+1/k 10)*H*L ∧
      (T+delayA k+1/k 10)*(u 7-mobile z) ≤ (1/k 10)*(z 6-u 6) := by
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
  obtain ⟨z,hz,le,eq⟩ := maximum w.core hu b g d f f
  rw [adjustable_balance hd hg hb,hf] at eq
  have j : k 7*z 5+m*E ≤ 11*H*L := by
    have h := w.flux z hz
    simp only [Pi.sub_apply] at h
    linarith only [abs_le.mp h,small,mul_le_mul_of_nonneg_right ph w.ln]
  have a : mobile z ≤ 11*(T+1/k 10)*H*L := by
    have nz := w.core.nonneg _ hz
    have nn : 0 ≤ loadX b g d f f z := by
      unfold loadX read
      change 0 < b at pb
      change 0 < g at pg
      change 0 < d at pd
      have p := nz 0
      have q := nz 1
      have r := nz 2
      have s := nz 7
      have y := nz 6
      positivity
    have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (w.core.totals _ hz) 0
    have en : 0 ≤ E := by linarith only [te,nz 0,nz 1,nz 2,nz 3,nz 5,nz 7]
    change mobile z ≤ 11*(T+f)*H*L
    rw [tt]
    linarith only [eq,mul_nonneg pf.le (mul_nonneg w.hm en),mul_nonneg w.hm nn,
      mul_le_mul_of_nonneg_left j (add_pos (add_pos pb pg) pf).le]
  have n := w.core.nonneg _ hu
  have low : (b+g+d+f)*u 7 ≤ read b g d f u := by
    unfold read
    linarith only [mul_nonneg (add_pos (add_pos pb pg) pd).le (n 0),
      mul_nonneg (add_pos pb pg).le (n 1),mul_nonneg pb.le (n 2)]
  have high := (mobile_bounds pb pg pd pf (w.core.nonneg _ hz)).2
  refine ⟨z,hz,a,?_⟩
  unfold loadX at le
  rw [tt]
  change (b+g+d+f)*(u 7-mobile z) ≤ f*(z 6-u 6)
  linarith only [le,low,high]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.range_load
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

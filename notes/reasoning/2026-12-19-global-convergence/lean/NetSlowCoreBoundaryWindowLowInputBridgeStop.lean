import NetSlowCoreBoundaryWindowLowInputBridgePeak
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

set_option maxHeartbeats 1500000 in
theorem bridge_stop (w : Bridge k m E R M a b S v) (hu : u ∈ S)
    (high : mag5 (u-v) = M) : False := by
  obtain ⟨z,hz,c,d,side,_,eq,up,low,alt⟩ := bridge_peak w hu high
  have n := w.core.nonneg _ hz
  have kx := mul_nonneg (Critical.coeff w.hk).2.2.2.le (n 0)
  have sy : 0 ≤ c*(z 6-v 6) := by linarith only [low,w.pos]
  have py := mul_nonneg kx sy
  have pm := mul_pos w.hm (show 0 < c*(coupledRead k a d z-coupledRead k a d v) by
    linarith only [up,w.pos])
  rw [coupledRead_rate w.hk w.hp w.target] at eq
  have e := congrArg (fun t => c*t) eq
  rcases alt with ⟨rfl,h⟩|⟨ed,h⟩
  · linarith only [pm,py,e,mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr w.wa.2) (w.hk 7).le) h]
  subst d
  have tr : z 4+z 5+z 6+z 7 = R := congrFun (w.core.totals _ hz) 1
  have l : z 4 ≤ R := by linarith only [tr,n 5,n 6,n 7]
  have ad : -(c*mobile (z-v)) ≤ |mobile (z-v)| := by
    rcases side with rfl|rfl <;> linarith only [le_abs_self (mobile (z-v)),neg_le_abs (mobile (z-v))]
  have cost : 0 ≤ z 4*(c*mobile (z-v))+v 3*(c*(z 6-v 6)+c*(z 7-v 7)) := by
    have r : |z 7-v 7| ≤ M/40 := w.sensor z hz 0 (by decide)
    have g : M/5 ≤ c*(z 6-v 6)+c*(z 7-v 7) := by
      rcases side with hc|hc <;> rw [hc] at low ⊢ <;> linarith only [abs_le.mp r,low,w.pos]
    linarith only [mul_le_mul_of_nonneg_left ad (n 4),w.cross z hz,
      mul_le_mul_of_nonneg_right l (abs_nonneg (mobile (z-v))),
      mul_le_mul_of_nonneg_left g (w.hp.1 3).le,mul_pos (w.hp.1 3) w.pos]
  have t := bridge_split w hz
  simp only [Pi.sub_apply] at t
  have bn := mul_nonneg w.wb.1 (w.hk 5).le
  linarith only [pm,py,e,congrArg (fun x => b*c*x) t,
    congrArg (fun x => c*(z 5-v 5)*x) w.cancel,
    mul_nonneg bn cost,mul_nonneg (mul_nonneg bn (n 4)) h]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.bridge_stop
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

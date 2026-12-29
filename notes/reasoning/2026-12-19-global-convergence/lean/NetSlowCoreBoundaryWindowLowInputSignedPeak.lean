import NetSlowCoreBoundaryWindowLowInputSignedTransfer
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


theorem signed_error (w : Readout k m E R M a b S v) (hx : x ∈ S)
    (side : c = 1 ∨ c = -1) :
    c*regShift v x-M/8 ≤ c*dev k a 0 v x ∧ c*dev k a 0 v x ≤ c*regShift v x+M/8 ∧
    c*dev k a 0 v x ≤ c*(x 6-v 6)+M/10 := by
  have h : |x 7-v 7| ≤ M/40 := w.sensor x hx 0 (by decide)
  have t := (readout_error w hx).1
  unfold dev regShift
  rcases side with rfl|rfl <;> exact ⟨by linarith only [abs_le.mp h,abs_le.mp t],
    by linarith only [abs_le.mp h,abs_le.mp t],by linarith only [abs_le.mp t]⟩

theorem signed_peak (w : Readout k m E R M a b S v) (hu : u ∈ S)
    (side : c = 1 ∨ c = -1) (up : M/2 < c*dev k a 0 v u) :
    ∃ x ∈ S, coupledRead k a b (velocity k m E R x) = 0 ∧
      c*dev k a 0 v u ≤ c*dev k a b v x ∧ 0 < c*(x 5-v 5) := by
  obtain ⟨z,hz,e,l⟩ := signed_read w.core hu v a 0 side
  obtain ⟨x,hx,t,g⟩ := signed_read w.core hu v a b side
  have p := up.trans_le (l u hu)
  have pm := mul_pos w.hm (show 0 < c*dev k a 0 v z by linarith only [p,w.pos])
  have py := mul_nonneg (mul_nonneg (Critical.coeff w.hk).2.2.2.le (w.core.nonneg _ hz 0))
    (show 0 ≤ c*(z 6-v 6) by linarith only [p,w.pos,(signed_error w hz side).2.2])
  rw [coupledRead_rate w.hk w.hp w.target] at e
  have bp : 0 < b*(c*(z 5-v 5)) := by
    apply pos_of_mul_pos_left _ (add_pos (add_pos (w.hk 6) (w.hk 7))
      (mul_pos (w.hk 5) (w.hp.1 3))).le
    unfold dev at pm
    linarith only [pm,py,congrArg (fun y => c*y) e,congrArg (fun y => c*(z 5-v 5)*y) w.cancel]
  have diff (y : Species) : c*dev k a b v y = c*dev k a 0 v y+b*(c*(y 5-v 5)) := by
    unfold dev coupledRead
    ring
  refine ⟨x,hx,t,by linarith only [l u hu,g z hz,diff z,bp],?_⟩
  apply pos_of_mul_pos_right _ w.wb.1
  linarith only [l x hx,g z hz,diff x,diff z,bp]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.signed_peak
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

import NetSlowCoreBoundaryWindowLowInputSignedPool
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


set_option maxHeartbeats 1800000 in
theorem signed_stop (w : Readout k m E R M a b S v) (hu : u ∈ S)
    (hit : |u 5-v 5| = M) (e : vel k m E R u v 5 = 0)
    (bd : ∀ x ∈ S, |x 5-v 5| ≤ M) (hx : x ∈ S) : mag5 (x-v) ≤ 0 := by
  rcases w.pos.eq_or_lt with h|h
  · by_contra! gt
    let c := sg (dev k a 0 v x)
    have side : c = 1 ∨ c = -1 := by unfold c sg; split <;> norm_num
    have t : c*dev k a 0 v x = |dev k a 0 v x| := AllCapture.hit _
    have up : M/2 < c*dev k a 0 v x := by
      unfold dev at t ⊢
      linarith only [t,h,gt,(readout_error w hx).2]
    obtain ⟨z,hz,_,_,p⟩ := signed_peak w hx side up
    rcases side with hc|hc <;> rw [hc] at p <;> linarith only [p,abs_le.mp (bd z hz),h]
  let c := -sg (u 5-v 5)
  have side : c = 1 ∨ c = -1 := by unfold c sg; split <;> norm_num
  have s : c*(u 5-v 5) = -M := by rw [← hit]; unfold c; rw [neg_mul,AllCapture.hit]
  have up : M/2 < c*dev k a 0 v u := by
    linarith only [(signed_transfer w hu side s e).1,(signed_error w hu side).1,h]
  obtain ⟨z,hz,eq,high,pos⟩ := signed_peak w hu side up
  have lim : c*(z 5-v 5) ≤ M := by
    rcases side with hc|hc <;> rw [hc] <;> linarith only [abs_le.mp (bd z hz)]
  obtain ⟨l,r⟩ := signed_pool w hu hz side s e high pos lim
  have n := w.core.nonneg _ hz
  have sy : 0 ≤ c*(z 6-v 6) := by
    have q : |z 7-v 7| ≤ M/40 := w.sensor z hz 0 (by decide)
    unfold regShift at l
    rcases side with hc|hc <;> rw [hc] at l ⊢ <;> linarith only [l,h,abs_le.mp q]
  have py := mul_nonneg (mul_nonneg (Critical.coeff w.hk).2.2.2.le (n 0)) sy
  have pm := mul_pos w.hm (show 0 < c*dev k a b v z by linarith only [up,h,high])
  have cost : 0 ≤ z 4*(c*mobile (z-v))+v 3*(c*regShift v z) := by
    have q : |mobile (z-v)| ≤ M/40 := w.sensor z hz 3 (by decide)
    have g : -M/40 ≤ c*mobile (z-v) := by
      rcases side with hc|hc <;> rw [hc] <;> linarith only [abs_le.mp q]
    linarith only [r,mul_le_mul_of_nonneg_left g (n 4),mul_nonneg (n 4) h.le]
  have t := readout_split w hz
  simp only [Pi.sub_apply] at t
  have bn := mul_nonneg w.wb.1 (w.hk 5).le
  unfold dev at pm
  unfold regShift at cost
  rw [coupledRead_rate w.hk w.hp w.target] at eq
  linarith only [pm,py,congrArg (fun y => c*y) eq,congrArg (fun y => b*c*y) t,
    congrArg (fun y => c*(z 5-v 5)*y) w.cancel,
    mul_nonneg bn cost,mul_nonneg (mul_nonneg bn (n 4)) pos.le]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.signed_stop
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

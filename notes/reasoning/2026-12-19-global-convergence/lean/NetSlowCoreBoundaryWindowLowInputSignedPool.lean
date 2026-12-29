import NetSlowCoreBoundaryWindowLowInputSignedPeak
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
theorem signed_pool (w : Readout k m E R M a b S v) (hu : u ∈ S) (hx : x ∈ S)
    (side : c = 1 ∨ c = -1) (hit : c*(u 5-v 5) = -M)
    (e : vel k m E R u v 5 = 0) (high : c*dev k a 0 v u ≤ c*dev k a b v x)
    (pos : 0 < c*(x 5-v 5)) (bd : c*(x 5-v 5) ≤ M) :
    M/2 ≤ c*regShift v x ∧ x 4*M ≤ 16*v 3*(c*regShift v x) := by
  obtain ⟨l,t,r⟩ := signed_transfer w hu side hit e
  have diff : c*dev k a b v x = c*dev k a 0 v x+b*(c*(x 5-v 5)) := by
    unfold dev coupledRead
    ring
  have g : c*regShift v u ≤ c*regShift v x+b*(c*(x 5-v 5))+M/4 := by
    linarith only [diff,high,(signed_error w hu side).1,(signed_error w hx side).2.1]
  have j : c*regShift v u ≤ 2*(c*regShift v x) := by
    linarith only [g,t,l,mul_le_mul_of_nonneg_left bd w.wb.1]
  have p : M/2 ≤ c*regShift v x := by linarith only [j,l]
  have n : 0 ≤ c*regShift v x := by linarith only [p,w.pos]
  have q := mul_le_mul_of_nonneg_left j (w.hp.1 3).le
  have pn := mul_nonneg (w.hp.1 3).le n
  have tr : x 4+x 5+regShift v x = u 4+u 5+regShift v u := by
    have a : x 4+x 5+x 6+x 7 = R := congrFun (w.core.totals _ hx) 1
    have b : u 4+u 5+u 6+u 7 = R := congrFun (w.core.totals _ hu) 1
    unfold regShift
    linarith only [a,b]
  refine ⟨p,?_⟩
  rcases side with rfl|rfl
  · have rx : x 4 ≤ u 4 := by
      linarith only [tr,g,hit,w.pos,mul_le_mul_of_nonneg_right w.wb.2 pos.le]
    linarith only [mul_le_mul_of_nonneg_right rx w.pos,r,q,pn]
  have rx : x 4 ≤ u 4+5*(-1*regShift v x) := by
    linarith only [tr,hit,bd,l,p,w.pos]
  have sm : M ≤ 2*v 3 := by
    have a := congrFun (w.core.totals _ hu) 0
    have b := congrFun w.tv 0
    have h : |mobile (u-v)| ≤ M/40 := w.sensor u hu 3 (by decide)
    simp [envzCons] at a b
    simp only [mobile,Pi.sub_apply] at h
    linarith only [a,b,abs_le.mp h,hit,w.pos,w.core.nonneg _ hu 3]
  linarith only [mul_le_mul_of_nonneg_right rx w.pos,r,q,pn,mul_le_mul_of_nonneg_right sm n]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.signed_pool
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

import NetSlowCoreBoundaryWindowLowInputSignedRead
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

theorem readout_split (w : Readout k m E R M a b S v) (hu : u ∈ S) :
    k 5*(u 3*u 4-v 3*v 4) = -k 5*u 4*(mobile (u-v)+(u-v) 5)
      -k 5*v 3*((u-v) 6+(u-v) 7+(u-v) 5) := by
  have e := congrFun (w.core.totals _ hu) 0
  have f := congrFun w.tv 0
  have g := congrFun (w.core.totals _ hu) 1
  have h := congrFun w.tv 1
  simp [envzCons] at e f g h
  simp only [mobile,Pi.sub_apply]
  linear_combination k 5*u 4*(e-f) + k 5*v 3*(g-h)


def regShift (v z : Species) := z 6-v 6+(z 7-v 7)

set_option maxHeartbeats 1800000 in
theorem signed_transfer (w : Readout k m E R M a b S v) (hz : x ∈ S)
    (side : c = 1 ∨ c = -1) (hit : c*(x 5-v 5) = -M) (e : vel k m E R x v 5 = 0) :
    M ≤ c*regShift v x ∧ 4*b*M ≤ c*regShift v x ∧ x 4*M ≤ 2*v 3*(c*regShift v x) := by
  have h : (k 6+k 7+k 5*v 3+m+k 5*x 4)*(x-v) 5 =
      -(k 5*x 4)*mobile (x-v)-(k 5*v 3)*((x-v) 6+(x-v) 7) := by
    have l := readout_split w hz
    simp [vel,velocity,envz_field] at e
    simp only [Pi.sub_apply] at l ⊢
    linarith only [l,e]
  have g := add_pos (w.hk 6) (w.hk 7)
  have p := mul_pos (w.hk 5) (w.hp.1 3)
  have n := mul_nonneg (w.hk 5).le (w.core.nonneg _ hz 4)

  have q : 4*b*(k 5*v 3) ≤ k 6+k 7+k 5*v 3 := by
    apply le_of_mul_le_mul_left _ (add_pos g p)
    linarith only [sq_nonneg (k 6+k 7-k 5*v 3),mul_pos (w.hk 6) p,
      mul_nonneg w.wa.1 (mul_pos (w.hk 7) p).le,congrArg (fun r => r*(k 5*v 3)) w.cancel]
  have s : |mobile (x-v)| ≤ M/40 := w.sensor x hz 3 (by decide)
  have l : c*mobile (x-v) ≤ M/40 := by
    rcases side with rfl|rfl <;> linarith only [abs_le.mp s]
  simp only [Pi.sub_apply] at h
  have t : (k 6+k 7+k 5*v 3)*M + k 5*x 4*M/2 ≤ k 5*v 3*(c*regShift v x) := by
    unfold regShift
    linarith only [congrArg (fun y => c*y) h,
      congrArg (fun y => (k 6+k 7+k 5*v 3+m+k 5*x 4)*y) hit,
      mul_le_mul_of_nonneg_left l n,mul_nonneg n w.pos,mul_nonneg w.hm.le w.pos]
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ p
    linarith only [t,mul_nonneg g.le w.pos,mul_nonneg n w.pos]
  · apply le_of_mul_le_mul_left _ p
    linarith only [t,mul_le_mul_of_nonneg_right q w.pos,mul_nonneg n w.pos]
  apply le_of_mul_le_mul_left _ (w.hk 5)
  linarith only [t,mul_nonneg (add_pos g p).le w.pos]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.signed_transfer
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

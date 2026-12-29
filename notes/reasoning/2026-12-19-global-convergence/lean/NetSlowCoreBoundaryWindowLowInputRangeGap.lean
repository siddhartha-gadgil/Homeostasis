import NetSlowCoreBoundaryWindowLowInputRangeOutput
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


set_option maxHeartbeats 1600000 in
theorem range_gap {q r i j l f : ℝ}
    (ph : 1 ≤ H) (bn : 0 ≤ b) (bf : f ≤ b)
    (ln : 0 ≤ l) (lo : l ≤ q) (hi : q ≤ r) (margin : H*q+1 ≤ H)
    (big : 8*H*b ≤ a)
    (pos : i ≤ (a+b)*r-a*q) (neg : j ≤ a*q-(a-b)*l)
    (low : a*q ≤ (a+i+b+f)*l+f)
    (high : (a-j-b-f)*r ≤ a*q+f) :
    i ≤ 19*H*b ∧ j ≤ 19*H*b := by
  have hp := one_pos.trans_le ph
  have qp : q ≤ 1 := by apply le_of_mul_le_mul_left _ hp; linarith only [margin]
  have lp := lo.trans qp
  have rp := (ln.trans lo).trans hi
  have d := sub_nonneg.mpr (lo.trans hi)
  have t : a*(r-l) ≤ q*(a*(r-l))+4*b*(r-l)+8*b := by
    linarith only [low,high,mul_le_mul_of_nonneg_right pos ln,mul_le_mul_of_nonneg_right neg rp,
      mul_le_mul_of_nonneg_right bf ln,mul_le_mul_of_nonneg_right bf rp,bf,
      mul_le_mul_of_nonneg_right lp (mul_nonneg bn rp),mul_le_mul_of_nonneg_right lp bn]
  have an : 0 ≤ a := le_trans (by positivity) big
  have u : a*(r-l) ≤ 16*H*b := by
    linarith only [mul_le_mul_of_nonneg_left t hp.le,mul_le_mul_of_nonneg_right big d,
      mul_le_mul_of_nonneg_right margin (mul_nonneg an d)]
  have v : 8*b ≤ a := by linarith only [big,mul_le_mul_of_nonneg_right ph bn]
  constructor <;> linarith only [u,pos,neg,mul_le_mul_of_nonneg_right hi an,
    mul_le_mul_of_nonneg_right lo an,mul_le_mul_of_nonneg_right lp bn,
    mul_le_mul_of_nonneg_right ph bn,mul_le_mul_of_nonneg_right v d,bn]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.range_gap
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

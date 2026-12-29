import NetSlowCoreBoundaryWindowLowInputDirectedGlobal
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
variable {ε U c : ℝ}

theorem directed_floor (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 < m)
    (slow : 8*SlowCore.speed k E R ≤ m)
    (exit : 9*SlowCore.speed k E R ≤ k 1)
    (mix : (9*k 1+8*k 0+9*k 2+8*k 0*(k 2/(k 3+k 4)))*SlowCore.speed k E R ≤
      k 1*k 10/2)
    (floor : 16*k 0*input k*SlowCore.speed k E R ≤ m*k 1*k 10) :
    Cut.ClassGlobal k m E R := by
  apply directed_global hk he hr hm slow
  left
  have p := speed_pos hk he hr
  have t := add_pos (hk 3) (hk 4)
  have a : supplyCost k m ≤ m+k 2 := by
    unfold supplyCost
    have e := (div_le_iff₀ (add_pos t hm)).mpr
      (show (k 4+m)*k 2 ≤ k 2*(k 3+k 4+m) by linarith only [mul_pos (hk 2) (hk 3)])
    linarith only [e]
  have b : supplyCost k m ≤ m+input k+m*(k 2/(k 3+k 4)) := by
    have e := div_le_div_of_nonneg_left (mul_pos (add_pos (hk 4) hm) (hk 2)).le t
      (show k 3+k 4 ≤ k 3+k 4+m by linarith)
    unfold supplyCost input
    rw [← mul_div_assoc,add_assoc m,← add_div,show k 2*k 4+m*k 2 = (k 4+m)*k 2 by ring]
    exact add_le_add le_rfl e
  linarith only [mul_le_mul_of_nonneg_right a (mul_pos hm p).le,
    mul_le_mul_of_nonneg_right b (mul_pos (hk 0) p).le,
    mul_le_mul_of_nonneg_right exit (sq_nonneg m),mul_le_mul_of_nonneg_right mix hm.le,floor]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.directed_floor
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

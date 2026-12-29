import NetSlowCoreBoundaryWindowLowInputAllTransfer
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

theorem room_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hy : m = 0 → Growth.Y k < R)
    (load : 9*input k ≤ k 1) (ex : 1000 ≤ k 10*holdTime k)
    (slow : 1000*transit k*SlowCore.speed k E R ≤ 1)
    (sel : 820*transit k*k 7*k 5*R ≤ k 6+k 7 ∨ 6*(Growth.Y k+4*E) ≤ R) :
    Cut.ClassGlobal k m E R := by
  have w := clock_read hk ex
  apply transfer_either hk he hr hm hy (H:=1) le_rfl load ex
    (by linarith only [ex,mul_le_mul_of_nonneg_left w.bounds.1 (hk 10).le])
    (by simpa using slow)
  right
  unfold roomTest
  have p := mul_pos (hk 5) hr
  have j := add_pos (hk 6) (hk 7)
  have n := mul_nonneg (hk 5).le (le_max_left (0:ℝ) (R-Growth.Y k-4*E))
  rcases sel with l|l
  · linarith only [l,n]
  unfold SlowCore.speed at slow
  rw [mul_min_of_nonneg _ _ (by have := w.pt; positivity),min_le_iff] at slow
  rcases slow with h|h
  · have a : 82*R ≤ 100*max 0 (R-Growth.Y k-4*E) := by
      linarith only [l,hr,le_max_right (0:ℝ) (R-Growth.Y k-4*E)]
    linarith only [mul_le_mul_of_nonneg_right h p.le,mul_le_mul_of_nonneg_left a (hk 5).le,j]
  rw [← mul_div_assoc,div_le_iff₀ j] at h
  linarith only [h,n,mul_pos (mul_pos w.pt (hk 7)) (mul_pos (hk 5) he),
    mul_pos (mul_pos w.pt (hk 7)) p]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.room_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

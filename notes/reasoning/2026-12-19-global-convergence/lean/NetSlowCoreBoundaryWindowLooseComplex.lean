import NetSlowCoreBoundaryWindowLooseQuick
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Loose
open Excess
variable {q e M : ℝ} {w : Six}

set_option maxHeartbeats 900000 in
theorem delivered (d : Data k m E R q S v) (b : Bounds S v smallW M)
    (slow : 2*(k 5*v 4) ≤ 3*q) (hu : u ∈ S) :
    k 7*|u 5-v 5| ≤ 38*q*M ∧ |u 5-v 5| < 2*M := by
  obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hu (F := fun x => x 5)
    (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 5) v
  have t := d.ref.hp.2 5
  have f : (k 6+k 7+m)*(z 5-v 5) = k 5*v 4*(z 3-v 3)+k 5*z 3*(z 4-v 4) := by
    simp [velocity,envz_field] at eq t
    linarith only [eq,t]
  have p := b.small hz b.first
  have g := b.small hz b.third.le
  have a : |z 3-v 3| ≤ 23*M := by rw [abs_sub_comm]; simpa [coord] using p
  have r : |z 4-v 4| ≤ 123*M := by
    simp [coord] at g
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp g,abs_le.mp a]
  have pos := mul_pos (d.hk 5) (d.ref.hp.1 4)
  have nn := mul_nonneg (d.hk 5).le (d.core.nonneg _ hz 3)
  have h := abs_add_le (k 5*v 4*(z 3-v 3)) (k 5*z 3*(z 4-v 4))
  rw [← f,abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg (add_pos (d.hk 6) (d.hk 7)) d.hm),
    abs_mul,abs_of_pos pos,abs_mul,abs_of_nonneg nn] at h
  have y : k 7*|u 5-v 5| ≤ 38*q*M := by
    linarith only [h,mul_le_mul_of_nonneg_left a pos.le,mul_le_mul_of_nonneg_left r nn,
      mul_le_mul_of_nonneg_right (ratio_bound d hz) b.pos.le,
      mul_le_mul_of_nonneg_right slow b.pos.le,mul_pos d.pq b.pos,
      mul_nonneg (d.hk 6).le (abs_nonneg (z 5-v 5)),mul_nonneg d.hm (abs_nonneg (z 5-v 5)),
      mul_le_mul_of_nonneg_left lim (d.hk 7).le]
  refine ⟨y,?_⟩
  apply lt_of_mul_lt_mul_left _ (d.hk 7).le
  linarith only [y,mul_pos d.pq b.pos,mul_le_mul_of_nonneg_right d.kin.choose_spec.transfer b.pos.le]

end Loose

end Window
end Rim
#print axioms Rim.Window.Loose.delivered
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

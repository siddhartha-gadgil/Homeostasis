import NetSlowCoreBoundaryWindowLooseComplex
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
theorem nucleotide (d : Data k m E R q S v) (b : Bounds S v smallW M)
    (slow : 2*(k 5*v 4) ≤ 3*q) (hu : u ∈ S) :
    |u 1-v 1| < 4*M := by
  obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hu (F := fun x => x 1)
    (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 1) v
  have t := d.ref.hp.2 1
  have f : (k 1+k 2+m)*(z 1-v 1) =
      k 0*(z 0-v 0)+k 3*(z 2-v 2)+k 7*(z 5-v 5) := by
    simp [velocity,envz_field] at eq t
    linarith only [eq,t]
  have x := b.small hz b.fifth
  have h := removal d b hz
  have a : |z 0-v 0| ≤ 35*M := by
    simp [coord] at x
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp x,abs_le.mp h]
  have y : |z 2-v 2| ≤ 2*M := by simpa [coord,smallW,mul_comm] using b.limits z hz 5
  have l := d.kin.choose_spec
  have p := add_pos_of_pos_of_nonneg (add_pos (d.hk 1) (d.hk 2)) d.hm
  have g := congrArg abs f
  rw [abs_mul,abs_of_pos p] at g
  have r := g.le.trans ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl))
  rw [abs_mul,abs_of_pos (d.hk 0),abs_mul,abs_of_pos (d.hk 3),
    abs_mul,abs_of_pos (d.hk 7)] at r
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [r,mul_le_mul_of_nonneg_left lim p.le,
    mul_le_mul_of_nonneg_left a (d.hk 0).le,mul_le_mul_of_nonneg_left y (d.hk 3).le,
    (delivered d b slow hz).1,mul_le_mul_of_nonneg_right l.adp b.pos.le,
    mul_le_mul_of_nonneg_right l.release b.pos.le,mul_le_mul_of_nonneg_right l.turnover b.pos.le,
    mul_pos (d.hk 2) b.pos,mul_pos (d.hk 4) b.pos,mul_nonneg d.hm b.pos.le,mul_pos d.pq b.pos]

theorem atp (d : Data k m E R q S v) (b : Bounds S v smallW M)
    (slow : 2*(k 5*v 4) ≤ 3*q) (hu : u ∈ S) :
    |u 2-v 2| < 2*M := by
  obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hu (F := fun x => x 2)
    (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 2) v
  have t := d.ref.hp.2 2
  have f : (k 3+k 4+m)*(z 2-v 2) = k 2*(z 1-v 1) := by
    simp [velocity,envz_field] at eq t
    linarith only [eq,t]
  have p := add_pos_of_pos_of_nonneg (add_pos (d.hk 3) (d.hk 4)) d.hm
  have g := congrArg abs f
  rw [abs_mul,abs_of_pos p,abs_mul,abs_of_pos (d.hk 2)] at g
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [g,mul_le_mul_of_nonneg_left lim p.le,
    mul_lt_mul_of_pos_left (nucleotide d b slow hz) (d.hk 2),
    mul_le_mul_of_nonneg_right d.kin.choose_spec.select b.pos.le,mul_nonneg d.hm b.pos.le]

end Loose

end Window
end Rim
#print axioms Rim.Window.Loose.atp
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

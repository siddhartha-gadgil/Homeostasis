import NetSlowCoreBoundaryWindowLooseShift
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

theorem correction_rate (hk : ∀ i, 0 < k i) (m E R : ℝ) (x : Species) :
    adjust k (velocity k m E R x) =
      -m*adjust k x - ratio k*k 0*x 0+k 4*x 2 := by
  have f : k 1*ratio k = k 2*(1-τ k) := by
    have a := hk 1
    have b := hk 3
    have c := hk 4
    unfold ratio τ
    field_simp
    ring
  have g : (k 3+k 4)*(1-τ k) = k 4 := by
    have b := hk 3
    have c := hk 4
    unfold τ
    field_simp
    ring
  unfold adjust
  simp [velocity,envz_field]
  linear_combination x 1*f + x 2*g

set_option maxHeartbeats 1200000 in
theorem drift (d : Data k m E R q S v) (u : Species) (i : Bool)
    (eq : row k i (velocity k m E R u) = 0) :
    m*row k i (u-v) + ratio k*k 0*(u 0-v 0) =
      (if i then k 6 else k 7)*(row k (!i) (u-v)-row k i (u-v)) +
      (if i then k 5*v 4*(u 3-v 3)+k 5*u 3*(u 4-v 4) else 0) := by
  have a : row k i (velocity k m E R v) = 0 := by
    rw [show velocity k m E R v = 0 from funext d.ref.hp.2]
    simp [row,adjust]
  unfold row at a eq
  rw [correction_rate d.hk] at a eq
  cases i <;> simp [row,adjust,velocity,envz_field] at eq a ⊢ <;> linarith only [eq,a]

end Loose

end Window
end Rim
#print axioms Rim.Window.Loose.drift
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

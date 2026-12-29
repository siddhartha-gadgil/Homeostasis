import NetSlowCoreBoundaryWindowMobileShift
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Mobile
open Excess Loose
variable {q e M : ℝ} {w : Six}

theorem correction_rate (hk : ∀ i, 0 < k i) (m E R : ℝ) (x : Species) :
    adjust k (velocity k m E R x) =
      -m*adjust k x - (1-tilt k)*ratio k*k 0*(x 0+x 7)+k 4*x 2-tilt k*m*R := by
  have p := add_pos (hk 10) (mul_pos (Critical.coeff hk).1 (hk 0))
  have e : tilt k*(k 10+ratio k*k 0) = ratio k*k 0 := div_mul_cancel₀ _ p.ne'
  have r : velocity k m E R x 4 - velocity k m E R x 3 =
      k 10*x 7-k 4*x 2+m*(R-(x 4-x 3)) := by
    simp [velocity,envz_field]
    ring
  change (1-tilt k)*Loose.adjust k (velocity k m E R x) -
    tilt k*(velocity k m E R x 4 - velocity k m E R x 3) = _
  rw [Loose.correction_rate hk,r]
  unfold Loose.adjust adjust
  linear_combination -x 7*e

set_option maxHeartbeats 1200000 in
theorem drift (d : Data k m E R q S v) (u : Species) (i : Bool)
    (eq : row k i (velocity k m E R u) = 0) :
    m*row k i (u-v) + (1-tilt k)*ratio k*k 0*((u 0-v 0)+(u 7-v 7)) =
      (if i then k 6 else k 7)*(row k (!i) (u-v)-row k i (u-v)) +
      (if i then k 5*v 4*(u 3-v 3)+k 5*u 3*(u 4-v 4) else 0) := by
  have a : row k i (velocity k m E R v) = 0 := by
    rw [show velocity k m E R v = 0 from funext d.ref.hp.2]
    simp [row,adjust]
  unfold row at a eq
  rw [correction_rate d.hk] at a eq
  cases i <;> simp [row,adjust,velocity,envz_field] at eq a ⊢ <;> linarith only [eq,a]

end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.drift
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

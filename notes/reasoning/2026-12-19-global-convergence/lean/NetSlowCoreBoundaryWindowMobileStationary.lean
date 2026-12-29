import NetSlowCoreBoundaryWindowMobileBox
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

set_option maxHeartbeats 1600000 in
theorem stationary (d : Data k m E R q S v) (hu : u ∈ S)
    {δ a b g n σ l : ℝ} {A : ℝ}
    (bal : A*(u 4-v 4)-δ*k 8*u 0*(u 6-v 6)+m*coord (u-v) 2 =
      form δ a b g n (velocity k m E R u))
    (eq : form l a b g n (velocity k m E R u) = 0) :
    rate δ A (k 8*u 0) (k 8*v 6) (k 9+k 10+m+k 8*v 6)
      (σ*coord (u-v) 0) (σ*coord (u-v) 1) (σ*coord (u-v) 2)
      (σ*(u 7-v 7)) (σ*coord (u-v) 4) m l = 0 := by
  have p := d.ref.hp.2 7
  have diff : form δ a b g n (velocity k m E R u) = (l-δ)*velocity k m E R u 7 := by
    unfold form at eq ⊢
    linarith only [eq]
  rw [diff] at bal
  have y := output d.ref.tv (d.core.totals u hu)
  have row : velocity k m E R u 7 = k 8*u 0*(u 6-v 6)+k 8*v 6*coord (u-v) 4-
      (k 9+k 10+m+k 8*v 6)*(u 7-v 7) := by
    simp [coord,velocity,envz_field] at p ⊢
    linarith only [p]
  rw [row,y] at bal
  simp [coord] at bal
  have j := congrArg (fun t : ℝ => σ*t) bal
  simp [coord,rate]
  linarith only [j]
end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.stationary
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

import NetSlowCoreBoundaryWindowLowInputWeightedGlobal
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


theorem offset_rate (hk : ∀ i, 0 < k i) (hp : Growth.PositiveSteady k m E R v)
    (ha : a*Growth.Y k = d) :
    coupledRead k a 0 (velocity k m E R x) =
      (1-a)*k 7*(x 5-v 5)-k 8*β k*(x 0*(x 6-d)+v 0*(d-v 6))-
      m*dev k a 0 v x := by
  have f (z : Species) : coupledRead k a 0 (velocity k m E R z) =
      (1-a)*k 7*z 5-k 8*β k*z 0*(z 6-d)-m*(coupledRead k a 0 z+a*(E+R))+
      0*(k 5*z 3*z 4-(k 6+k 7)*z 5) := by
    have t : β k*(k 9+k 10) = k 10 := div_mul_cancel₀ _ (add_pos (hk 9) (hk 10)).ne'
    unfold coupledRead
    rw [Critical.drift hk]
    simp only [velocity,envz_field]
    simp
    linarith only [congrArg (fun x => (1-a)*z 7*x) t,congrArg (fun x => k 8*β k*z 0*x) ha]
  have g := f v
  rw [show velocity k m E R v = 0 from funext hp.2,
    show coupledRead k a 0 0 = 0 by simp [coupledRead,Critical.W]] at g
  unfold dev
  linarith only [g,f x]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.offset_rate
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

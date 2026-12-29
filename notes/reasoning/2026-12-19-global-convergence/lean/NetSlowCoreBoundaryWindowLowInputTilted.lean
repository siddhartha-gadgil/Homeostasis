import NetSlowCoreBoundaryWindowLowInputRestGlobal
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

def coupledRead (k : Nine.Rates) (a b : ℝ) (x : Species) :=
  -a*Critical.W k x+(1-a)*(x 6+(1-β k)*x 7)+b*x 5

theorem coupledRead_rate (hk : ∀ i, 0 < k i) (hp : Growth.PositiveSteady k m E R v)
    (ha : a*Growth.Y k = v 6) :
    coupledRead k a b (velocity k m E R x) =
      (1-a)*k 7*(x 5-v 5)-k 8*β k*x 0*(x 6-v 6)-
      m*(coupledRead k a b x-coupledRead k a b v)+
      b*(k 5*(x 3*x 4-v 3*v 4)-(k 6+k 7)*(x 5-v 5)) := by
  have f (z : Species) : coupledRead k a b (velocity k m E R z) =
      (1-a)*k 7*z 5-k 8*β k*z 0*(z 6-v 6)-m*(coupledRead k a b z+a*(E+R))+
      b*(k 5*z 3*z 4-(k 6+k 7)*z 5) := by
    have t : β k*(k 9+k 10) = k 10 := div_mul_cancel₀ _ (add_pos (hk 9) (hk 10)).ne'
    unfold coupledRead
    rw [Critical.drift hk]
    simp only [velocity,envz_field]
    simp
    linarith only [congrArg (fun x => (1-a)*z 7*x) t,congrArg (fun x => k 8*β k*z 0*x) ha]
  have g := f v
  rw [show velocity k m E R v = 0 from funext hp.2,
    show coupledRead k a b 0 = 0 by simp [coupledRead,Critical.W]] at g
  linarith only [g,f x]

theorem coupledRead_peak (hs : Core k m E R S) (hu : u ∈ S) (v : Species) (a b : ℝ) :
    ∃ z ∈ S, coupledRead k a b (velocity k m E R z) = 0 ∧
      |coupledRead k a b u-coupledRead k a b v| ≤ |coupledRead k a b z-coupledRead k a b v| := by
  apply at_extreme hs hu (F:=coupledRead k a b)
  · unfold coupledRead
    have := continuous_W k
    fun_prop
  intro f y df
  have j := hasDerivAt_pi.mp df
  exact (((W_deriv f _ 0 j).const_mul (-a)).add
    (((j 6).add ((j 7).const_mul (1-β k))).const_mul (1-a))).add ((j 5).const_mul b)
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.coupledRead_peak
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

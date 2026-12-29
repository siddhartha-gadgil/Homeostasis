import NetSlowCoreBoundaryWindowLowInputRestOutput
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

theorem rest_gain (w : Rest k E R P T L M S v) :
    v 0 = P*(k 7*v 5) ∧ k 10*v 7 = k 7*v 5 ∧
    1000*v 7 ≤ v 0 ∧ 1000*(k 8*v 6) ≤ k 9+k 10 := by
  have a := w.hp.2 0
  have h := w.hp.2 7
  have y := w.hp.2 6
  have z := w.hp.2 2
  have t := w.hp.2 3
  have c := w.hp.2 5
  simp [envz_field] at a h y z t c
  have f : k 4*v 2 = k 7*v 5 := by linarith only [t,c]
  have o : k 10*v 7 = k 7*v 5 := by linarith only [y,h]
  have e : v 2 = (1/k 4)*(k 7*v 5) := by
    apply mul_left_cancel₀ (w.pos 4).ne'
    linarith only [f,congrArg (fun x => x*(k 7*v 5)) (mul_one_div_cancel (w.pos 4).ne')]
  have r : v 1 = (1/input k)*(k 7*v 5) := by
    apply mul_left_cancel₀ (w.pos 2).ne'
    linarith only [z,f,congrArg (fun x => x*(k 7*v 5)) w.atp,congrArg (fun x => k 3*x) e]
  have b : v 0 = P*(k 7*v 5) := by
    apply mul_left_cancel₀ (w.pos 0).ne'
    linarith only [a,h,congrArg (fun x => x*(k 7*v 5)) w.adp,congrArg (fun x => k 1*x) r]
  have d : 1000*v 7 ≤ v 0 := by
    linarith only [b,congrArg (fun x => P*x) o,mul_le_mul_of_nonneg_right w.exit (w.hp.1 7).le]
  refine ⟨b,o,d,?_⟩
  apply le_of_mul_le_mul_right _ (w.hp.1 0)
  linarith only [h,mul_le_mul_of_nonneg_left d (add_pos (w.pos 9) (w.pos 10)).le]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.rest_gain
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

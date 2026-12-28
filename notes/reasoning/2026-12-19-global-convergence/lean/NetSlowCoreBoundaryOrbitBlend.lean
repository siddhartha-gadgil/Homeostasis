import NetSlowCoreBoundaryOrbitLinear
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open Envelope
open Hex
namespace OrbitMetric

theorem tax_mix (i : Fin 9) (u v w : Fin 9 → ℝ) (a b c : ℝ) :
    tax i (fun j => a*u j+b*v j+c*w j) = a*tax i u + b*tax i v + c*tax i w := by
  fin_cases i <;> simp [tax] <;> ring

set_option maxHeartbeats 2500000 in
theorem chord (C : ℝ) (x : Minor) :
    compound C 0 0 x = compound 1 0 0 x +
      ((C-1)/3) • (compound 4 0 0 x - compound 1 0 0 x) := by
  ext i
  fin_cases i <;> simp [compound,smul_eq_mul] <;> ring

theorem value_mix (n : Fin 3) (i : Fin 9) (x : Minor) (C : ℝ) :
    value n i x (compound C 0 0 x) = value n i x (compound 1 0 0 x) +
      ((C-1)/3)*(value n i x (compound 4 0 0 x)-value n i x (compound 1 0 0 x)) := by
  let y := compound 1 0 0 x
  let z := compound 4 0 0 x
  have e := value_add n i x y (z-y) 1
  rw [one_smul,add_sub_cancel,one_mul] at e
  have a : value n i x (z-y) = value n i x z - value n i x y := by linarith only [e]
  unfold y z at a
  rw [chord,value_add,a]

theorem blend (i : Fin 9) (x : Minor) (C : ℝ) :
    (4-C)^3*control i 0 x + (4-C)^2*(C-1)*control i 1 x +
      (4-C)*(C-1)^2*control i 2 x + (C-1)^3*control i 3 x =
      3*(tax i (fun j => sizeQ C j x) - 200*family C i x (compound C 0 0 x)) := by
  simp only [sizeQ,family]
  rw [tax_mix,value_mix 0 i x C,value_mix 1 i x C,value_mix 2 i x C]
  simp [control,score]
  ring

end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.blend
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

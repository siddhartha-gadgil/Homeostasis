import NetSlowCoreBoundaryOrbitForms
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

set_option maxHeartbeats 4000000

theorem transform_id (x : Minor) : transform 0 x = x := by
  ext j
  fin_cases j <;> simp [transform,map0]

theorem transform_line (i : Fin 9) (x y : Minor) (t : ℝ) :
    transform i (x+t • y) = transform i x + t • transform i y := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [transform,map0,map1,map2,map3,map4,map5,map6,map7,map8,smul_eq_mul] <;> ring

theorem transform_smooth (i : Fin 9) : ContDiff ℝ 1 (transform i) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [transform,map0,map1,map2,map3,map4,map5,map6,map7,map8] <;> fun_prop

theorem value_line (n : Fin 3) (i : Fin 9) (x y : Minor) (t : ℝ) :
    value n i (x+t • y) (x+t • y) = value n i x x + 2*t*value n i x y + t^2*value n i y y := by
  unfold value
  rw [transform_line,mat_line]

theorem value_add (n : Fin 3) (i : Fin 9) (x y z : Minor) (t : ℝ) :
    value n i x (y+t • z) = value n i x y + t*value n i x z := by
  unfold value
  rw [transform_line,mat_add]

def family (C : ℝ) (i : Fin 9) (x y : Minor) :=
  (4-C)^2*value 0 i x y + 2*(4-C)*(C-1)*value 1 i x y + (C-1)^2*value 2 i x y

def sizeQ (C : ℝ) (i : Fin 9) (x : Minor) := family C i x x

theorem family_line (C : ℝ) (i : Fin 9) (x y : Minor) (t : ℝ) :
    sizeQ C i (x+t • y) = sizeQ C i x + 2*t*family C i x y + t^2*sizeQ C i y := by
  simp only [sizeQ,family,value_line]
  ring

theorem lower_bound {C : ℝ} (hc : C ∈ Icc 1 4) (i : Fin 9) (x : Minor) :
    9*Hex.mass (transform i x) ≤ sizeQ C i x := by
  have a := sub_nonneg.mpr hc.1
  have b := sub_nonneg.mpr hc.2
  have l (n) : Hex.mass (transform i x) ≤ value n i x x := lower n _
  unfold sizeQ family
  linarith only [mul_le_mul_of_nonneg_left (l 0) (sq_nonneg (4-C)),
    mul_le_mul_of_nonneg_left (l 1) (by positivity : 0 ≤ 2*(4-C)*(C-1)),
    mul_le_mul_of_nonneg_left (l 2) (sq_nonneg (C-1))]

end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.lower_bound
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

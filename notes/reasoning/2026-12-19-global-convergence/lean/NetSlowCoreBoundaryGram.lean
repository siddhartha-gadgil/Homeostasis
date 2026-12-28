import NetSlowCoreBoundaryScalarLimit
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open LeanTheory.CRN Matrix Growth.Jacobian
variable (P : Robust.Form)

def polar (f v : Species) := (f ⬝ᵥ (P *ᵥ v) + v ⬝ᵥ (P *ᵥ f))/2
def gram (f v : Species) := quad P f * quad P v - polar P f v ^ 2
def areaWeight (k : Nine.Rates) (m E R : ℝ) (u : Pair) :=
  gram P (velocity k m E R u.1) u.2

theorem polar_shift (f v : Species) (c : ℝ) :
    polar P f (v - c • f) = polar P f v - c * quad P f := by
  simp only [polar,quad,mulVec_sub,mulVec_smul,dotProduct_sub,sub_dotProduct,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem gram_shift (f v : Species) (c : ℝ) :
    gram P f (v - c • f) = gram P f v := by
  rw [gram,polar_shift,gram]
  simp only [polar,quad,mulVec_sub,mulVec_smul,dotProduct_sub,sub_dotProduct,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem area_smooth : ContDiff ℝ 1 (areaWeight P k m E R) := by
  have cv : ContDiff ℝ 1 (velocity k m E R) := (smooth_velocity k m E R).of_le (by norm_num)
  unfold areaWeight gram polar quad mulVec dotProduct
  fun_prop

theorem area_valid : AreaTest k m E R (areaWeight P k m E R) ∧
    quadratic (areaWeight P k m E R) := by
  refine ⟨⟨(area_smooth P).continuous,?_,fun x v c => gram_shift P _ v c⟩,?_⟩
  · intro x; simp [areaWeight,gram,polar,quad]
  intro x v c
  simp only [areaWeight,gram,polar,quad,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

end Rim
#print axioms Rim.area_valid
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

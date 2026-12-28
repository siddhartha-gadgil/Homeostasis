import NetSlowCoreBoundaryNinePlanes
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

theorem polar_split {f v : Species} (o : polar P f v = 0) (a b : ℝ) :
    quad P (a • f + b • v) = a^2 * quad P f + b^2 * quad P v := by
  simp only [quad,mulVec_add,mulVec_smul,dotProduct_add,add_dotProduct,
    dotProduct_smul,smul_dotProduct,smul_eq_mul]
  unfold polar at o
  linear_combination 2*a*b*o

theorem bessel (pos : coercive P) (L : Species →ₗ[ℝ] ℝ) {c : ℝ} (pc : 0 < c)
    (bd : ∀ x, tangent x → (L x)^2 < c * quad P x)
    {f v : Species} (hf : tangent f) (hv : tangent v) (o : polar P f v = 0) :
    (L f)^2 * quad P v + quad P f * (L v)^2 < c * (quad P f * quad P v) := by
  let a := quad P v * L f
  let b := quad P f * L v
  let u := a • f + b • v
  let t := (L f)^2 * quad P v + quad P f * (L v)^2
  have qf := pos _ hf
  have qv := pos _ hv
  have j : L u = t := by
    simp only [u,map_add,map_smul,smul_eq_mul,a,b,t]
    ring
  have e : quad P u = t * (quad P f * quad P v) := by
    rw [show u = a • f + b • v from rfl,polar_split P o]
    unfold a b t
    ring
  change t < _
  by_cases z : u = 0
  · rw [← j,z,map_zero]
    positivity
  have tu : tangent u := ⟨by simp [u,hf.1,hv.1],z⟩
  have pt : 0 < t := pos_of_mul_pos_left (e ▸ pos _ tu) (mul_pos qf qv).le
  have l := bd u tu
  rw [j,e,sq,← mul_assoc,mul_comm c t,mul_assoc] at l
  exact lt_of_mul_lt_mul_left l pt.le

end Rim
#print axioms Rim.bessel
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

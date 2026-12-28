import NetSlowCoreBoundaryGram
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

theorem full_apply (k : Nine.Rates) (m E R : ℝ) (x v : Species) :
    fderiv ℝ (velocity k m E R) x v = full k m x *ᵥ v := by
  have a := (envzNet.hasFDerivAt_massActionField k x).add
    (((hasFDerivAt_id (𝕜 := ℝ) x).const_sub (![0,E,0,0,R,0,0,0] : Species)).const_smul m)
  refine (DFunLike.congr_fun a.fderiv v).trans ?_
  change (envzNet.massActionJacobian k x).mulVecLin v + m • (-v) = _
  rw [full,scalar_apply,← smul_one_eq_diagonal,sub_mulVec,smul_mulVec,one_mulVec,
    mulVecLin_apply,smul_neg,sub_eq_add_neg]

def planeSlope (J : Robust.Form) (f v : Species) :=
  Robust.rate P J f * quad P v + quad P f * Robust.rate P J v

theorem gram_rate {f v : ℝ → Species} {J : Robust.Form}
    (a : HasDerivAt f (J *ᵥ f 0) 0) (b : HasDerivAt v (J *ᵥ v 0) 0)
    (o : polar P (f 0) (v 0) = 0) :
    HasDerivAt (fun t => gram P (f t) (v t)) (planeSlope P J (f 0) (v 0)) 0 := by
  have df := a.differentiableAt
  have dv := b.differentiableAt
  have j : DifferentiableAt ℝ (fun t => polar P (f t) (v t)) 0 := by
    unfold polar mulVec dotProduct
    fun_prop
  have z : HasDerivAt (fun t => polar P (f t) (v t)^2) 0 0 := by
    simpa [o] using! (j.hasDerivAt.pow 2)
  have d := ((hasDerivAt_quad P a).mul (hasDerivAt_quad P b)).sub z
  rw [sub_zero] at d
  exact d

end Rim
#print axioms Rim.gram_rate
#print axioms Rim.full_apply
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

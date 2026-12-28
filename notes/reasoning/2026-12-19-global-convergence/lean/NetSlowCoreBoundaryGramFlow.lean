import NetSlowCoreBoundaryGramSlope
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

theorem area_rate (u : Pair) (c : ℝ)
    (o : polar P (velocity k m E R u.1) (u.2 - c • velocity k m E R u.1) = 0) :
    fderiv ℝ (areaWeight P k m E R) u (areaField k m E R u) =
      planeSlope P (full k m u.1) (velocity k m E R u.1) (u.2 - c • velocity k m E R u.1) := by
  let y := fun t : ℝ => u + t • areaField k m E R u
  have e : y 0 = u := by simp [y]
  have dy : HasDerivAt y (areaField k m E R u) 0 := by
    simpa only [one_smul] using!
      (((hasDerivAt_id' (0:ℝ)).smul_const (areaField k m E R u)).const_add u)
  have d := ((area_smooth (k := k) (m := m) (E := E) (R := R) P).differentiable
    one_ne_zero u).hasFDerivAt.comp_hasDerivAt_of_eq 0 dy e.symm
  let f := fun t => velocity k m E R (y t).1
  let w := fun t => (y t).2 - c • f t
  let J := full k m u.1
  have z : f 0 = velocity k m E R u.1 := by simp [f,e]
  have b : w 0 = u.2 - c • velocity k m E R u.1 := by simp [w,e,z]
  have df : HasDerivAt f (J *ᵥ f 0) 0 := by
    rw [z]
    have a := ((smooth_velocity k m E R).differentiable (by norm_num) u.1).hasFDerivAt
    have l := a.comp_hasDerivAt_of_eq 0 dy.fst (congrArg Prod.fst e).symm
    rw [full_apply] at l
    exact l
  have dw : HasDerivAt w (J *ᵥ w 0) 0 := by
    have dv : HasDerivAt (fun t => (y t).2) (areaField k m E R u).2 0 := dy.snd
    have j := dv.sub (df.const_smul c)
    simp only [areaField,full_apply,z] at j
    rw [b,mulVec_sub,mulVec_smul]
    exact j
  have a := gram_rate P df dw (by rw [z,b]; exact o)
  rw [z,b] at a
  have eq : areaWeight P k m E R ∘ y = fun t => gram P (f t) (w t) :=
    funext fun t => (gram_shift P (f t) (y t).2 c).symm
  rw [eq] at d
  exact d.unique a

end Rim
#print axioms Rim.area_rate
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

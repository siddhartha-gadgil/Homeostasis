import NetSlowCoreBoundaryRimEscape
import VariationSphere
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
variable (q : Model k E R (region m E R))

theorem push_rate (hm : 0 ≤ m) (h : invariant k m E R S) (hx : x ∈ S)
    (t : ℝ) (v : Species) :
    HasDerivAt (fun s => q.push s x v)
      (fderiv ℝ (velocity k m E R) (q.move t x) (q.push t x v)) t := by
  let y := fun s => q.move s x
  have mem (s) : (m,y s) ∈ region m E R := by
    have a := (physical q hm h hx s).1
    exact inside hm ⟨h.1.nonneg _ a,h.1.totals _ a⟩
  have d := q.linearized mem (fun s => (physical q hm h hx s).2) (0,v) t
  rw [show y 0 = x by simp [y,Model.move]] at d
  have a := (ContinuousLinearMap.snd ℝ ℝ Species).hasFDerivAt.comp_hasDerivAt t d
  have e : (ContinuousLinearMap.snd ℝ ℝ Species) ∘ q.tangent (m,x) (0,v) =
      (fun s => q.push s x v) := by
    funext s
    exact (q.move_deriv s x v).symm
  rw [e,q.augment] at a
  rw [← Model.jacobian]
  exact a

theorem push_total (hm : 0 ≤ m) (h : invariant k m E R S) (hx : x ∈ S)
    {v : Species} (hv : envzCons v = 0) (t : ℝ) : envzCons (q.push t x v) = 0 := by
  let C := envzCons.toContinuousLinearMap
  have lin (y w : Species) : C (fderiv ℝ (velocity k m E R) y w) = -m • C w := by
    have e : C ∘ velocity k m E R = fun a => -m • (C a - ![E,R]) :=
      funext (Projection.velocity_mass k m E R)
    have d := (Sensor.smooth_velocity k m E R).differentiable (by norm_num) y
    have a := C.hasFDerivAt.comp y d.hasFDerivAt
    rw [e] at a
    exact DFunLike.congr_fun
      (a.unique (((C.hasFDerivAt (x := y)).sub_const ![E,R]).const_smul (-m))) w
  let g := fun s => Real.exp (m*s) • C (q.push s x v)
  have z (s : ℝ) : HasDerivAt g 0 s := by
    have u := C.hasFDerivAt.comp_hasDerivAt s (push_rate q hm h hx s v)
    rw [lin] at u
    convert (((hasDerivAt_id' s).const_mul m).exp.smul u) using 1
    all_goals first | rfl | (simp only [Function.comp_apply, mul_one, smul_smul]; module)
  have a := is_const_of_deriv_eq_zero (fun s => (z s).differentiableAt)
    (fun s => (z s).deriv) t 0
  have e : C v = 0 := hv
  change C (q.push t x v) = 0
  simpa [g,e,(Real.exp_pos _).ne'] using a

end Rim
#print axioms Rim.push_total
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

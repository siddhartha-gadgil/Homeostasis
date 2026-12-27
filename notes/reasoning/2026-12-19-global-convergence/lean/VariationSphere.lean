import VariationFixed
import VariationSeparate
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

structure Projection where
  P : Species →L[ℝ] Species
  into : ∀ v, envzCons (P v) = 0
  fixed : ∀ v, envzCons v = 0 → P v = v

theorem has_projection : Nonempty Projection := by
  let p := LinearMap.ker envzCons
  obtain ⟨r,hr⟩ := p.exists_isCompl
  exact ⟨⟨(p.projection r hr).toContinuousLinearMap,fun v => p.projection_apply_mem hr v,
    fun v h => p.projection_apply_of_mem_left hr h⟩⟩

namespace Projection
variable (d : Projection)

def cut (z : Covector Species) : Covector Species := z.comp d.P

theorem cut_apply (z : Covector Species) {v : Species} (hv : envzCons v = 0) :
    d.cut z v = z v := congrArg z (d.fixed v hv)

theorem nonzero {z : Covector Species} (hz : sensitive z) : d.cut z ≠ 0 := by
  obtain ⟨v,hv,ne⟩ := hz
  intro e
  exact ne ((d.cut_apply z hv).symm.trans (DFunLike.congr_fun e v))

def normals (k : Nine.Rates) (m E R : ℝ) (S : Set Species) : Set Bundle :=
  {u | u.1 ∈ S ∧ ‖u.2‖ = 1 ∧ d.cut u.2 = u.2 ∧ u.2 (velocity k m E R u.1) = 0}

theorem compact (h : IsCompact S) :
    IsCompact (d.normals k m E R S) := by
  have cv : Continuous (velocity k m E R) :=
    (smooth k E R).continuous.snd.comp (f := fun x : Species => (m,x))
      (continuous_const.prodMk continuous_id)
  have cl : IsClosed {u : Bundle | d.cut u.2 = u.2 ∧ u.2 (velocity k m E R u.1) = 0} :=
    (isClosed_eq (continuous_snd.clm_comp continuous_const) continuous_snd).inter
      (isClosed_eq (continuous_snd.clm_apply (cv.comp continuous_fst)) continuous_const)
  have a := (h.prod (isCompact_sphere (0:Covector Species) 1)).inter_right cl
  convert a using 1
  ext u
  simp [normals,and_assoc]

#print axioms compact
theorem velocity_mass (k : Nine.Rates) (m E R : ℝ) (x : Species) :
    envzCons (velocity k m E R x) = -m • (envzCons x - ![E,R]) := by
  ext i
  fin_cases i <;> simp [envzCons,velocity,envz_field] <;> ring

theorem linear_mass (k : Nine.Rates) (m E R : ℝ) (x v : Species)
    (hv : envzCons v = 0) : envzCons (fderiv ℝ (velocity k m E R) x v) = 0 := by
  let C := envzCons.toContinuousLinearMap
  have e : C ∘ velocity k m E R = fun y => -m • (C y - ![E,R]) :=
    funext (velocity_mass k m E R)
  have d : DifferentiableAt ℝ (velocity k m E R) x :=
    (Sensor.smooth_velocity k m E R).differentiable (by norm_num) x
  have a := C.hasFDerivAt.comp x d.hasFDerivAt
  rw [e] at a
  have b := a.unique (((C.hasFDerivAt (x := x)).sub_const ![E,R]).const_smul (-m))
  exact (DFunLike.congr_fun b v).trans (show -m • envzCons v = 0 by rw [hv,smul_zero])

def unit (z : Covector Species) := ‖d.cut z‖⁻¹ • d.cut z

theorem unit_mem (h : invariant k m E R S) {u : Bundle} (hu : u.1 ∈ S)
    (hz : sensitive u.2) (ortho : u.2 (velocity k m E R u.1) = 0) :
    (u.1,d.unit u.2) ∈ d.normals k m E R S := by
  have p := norm_pos_iff.mpr (d.nonzero hz)
  refine ⟨hu,by simp [unit,norm_smul,p.ne'],?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun w => ‖d.cut u.2‖⁻¹ • u.2 w) (d.fixed _ (d.into v))
  have f : envzCons (velocity k m E R u.1) = 0 := by
    rw [velocity_mass,h.1.totals _ hu,sub_self,smul_zero]
  change ‖d.cut u.2‖⁻¹ • d.cut u.2 (velocity k m E R u.1) = 0
  rw [d.cut_apply _ f,ortho,smul_zero]

#print axioms linear_mass
#print axioms unit_mem

end Projection
end
end GlobalEnvZ.Variation

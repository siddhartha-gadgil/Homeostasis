import NetSlowCoreBoundaryFiniteMotion
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Modes
variable {z : ℝ → Species} {V : Submodule ℂ Signal}

def regular (V : Submodule ℂ Signal) : Submodule ℂ Signal where
  carrier := {f | bounded f ∧ ∃ g ∈ V, ∀ t, HasDerivAt f (g t) t}
  zero_mem' := ⟨⟨0,by simp⟩,0,V.zero_mem,fun _ => hasDerivAt_const _ _⟩
  add_mem' := by
    rintro f g ⟨⟨a,ha⟩,u,hu,du⟩ ⟨⟨b,hb⟩,v,hv,dv⟩
    exact ⟨⟨a+b,fun t => (norm_add_le (f t) (g t)).trans (add_le_add (ha t) (hb t))⟩,
      u+v,V.add_mem hu hv,fun t => (du t).add (dv t)⟩
  smul_mem' := by
    rintro a f ⟨⟨b,hb⟩,u,hu,du⟩
    refine ⟨⟨‖a‖*b,fun t => ?_⟩,a • u,V.smul_mem a hu,fun t => (du t).const_mul a⟩
    rw [Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _)

theorem build (h : V ≤ regular V) : ∃ D : Module.End ℂ V, System D := by
  have aux : ∀ f : V, ∃ g : V, ∀ t, HasDerivAt f.val (g.val t) t := by
    intro f
    obtain ⟨g,hg,d⟩ := (h f.property).2
    exact ⟨⟨g,hg⟩,d⟩
  choose D hd using aux
  let A : Module.End ℂ V := {
    toFun := D
    map_add' := fun f g => Subtype.ext (funext fun t =>
      (hd (f+g) t).unique ((hd f t).add (hd g t)))
    map_smul' := fun r f => Subtype.ext (funext fun t =>
      (hd (r • f) t).unique ((hd f t).const_mul r)) }
  exact ⟨A,fun f => (h f.property).1,hd⟩

theorem harmonics (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (dz : ∀ t, HasDerivAt z (velocity k m E R (z t)) t)
    (F : Set ℂ) (finite : F.Finite) (imag : ∀ μ ∈ F, μ.re = 0)
    (mem : ∀ i, X z i ∈ Submodule.span ℂ (wave '' F)) :
    ∀ t, z t = z 0 := by
  let U := Submodule.span ℂ (wave '' F)
  let : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (finite.image wave)
  have h : U ≤ regular U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨μ,e,rfl⟩
    refine ⟨⟨1,fun t => ?_⟩,μ • wave μ,U.smul_mem μ
      (Submodule.subset_span (mem_image_of_mem _ e)),osc μ⟩
    simp [wave,Complex.norm_exp,imag μ e]
  obtain ⟨D,g⟩ := build h
  exact stationary hk hm dz mem g

end Modes
#print axioms Modes.harmonics
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

import NetSlowCoreBoundaryPure
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Modes
def character (μ : ℂ) : Multiplicative ℝ →* ℂ where
  toFun t := wave μ t.toAdd
  map_one' := by simp [wave]
  map_mul' x y := by simp [wave,mul_add,Complex.exp_add]

theorem independent : LinearIndependent ℂ wave := by
  have inj : Function.Injective character := by
    intro a b e
    have f : wave a = wave b := funext fun t => DFunLike.congr_fun e (Multiplicative.ofAdd t)
    have u := osc a 0
    rw [f] at u
    simpa [wave] using u.unique (osc b 0)
  exact (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp character inj

open scoped Classical in
theorem coefficient (μ : ℂ) :
    ∃ L : Signal →ₗ[ℂ] ℂ, ∀ ν, L (wave ν) = if μ = ν then 1 else 0 := by
  let w := (FunLike.evalLinearMap ℂ (ℂ →₀ ℂ) μ : (ℂ →₀ ℂ) →ₗ[ℂ] ℂ).comp independent.repr
  obtain ⟨L,h⟩ := w.exists_extend
  refine ⟨L,fun ν => ?_⟩
  have e := LinearMap.congr_fun h (⟨wave ν,Submodule.subset_span (mem_range_self ν)⟩)
  change L (wave ν) = _ at e
  rw [e]
  change (independent.repr ⟨wave ν,_⟩) μ = _
  rw [independent.repr_eq_single (i := ν)]
  · simp [Finsupp.single_apply]
  · rfl

end Modes
#print axioms Modes.coefficient
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

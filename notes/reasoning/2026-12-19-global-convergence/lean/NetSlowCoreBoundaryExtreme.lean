import NetSlowCoreBoundaryDouble
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Modes
variable {V : Submodule ℂ Signal} {D : Module.End ℂ V}

structure Extreme (V : Submodule ℂ Signal) (μ : ℂ) (L : Signal →ₗ[ℂ] ℂ) : Prop where
  real : μ.re = 0
  imag : μ.im ≠ 0
  nonzero : ∃ f ∈ V, L f ≠ 0
  constant : ∀ c : ℂ, L (fun _ => c) = 0
  deriv : ∀ f ∈ V, ∀ g : Signal, (∀ t, HasDerivAt f (g t) t) → L g = μ*L f
  pair : ∀ f ∈ V, ∀ g ∈ V, f*g ∈ V → L f*L g = 0

theorem extreme [FiniteDimensional ℂ V] (h : System D)
    (n : ∃ f : V, ∃ t, f.val t ≠ f.val 0) :
    ∃ μ L, Extreme V μ L := by
  classical
  obtain ⟨μ,e,i,u⟩ := highest h n
  obtain ⟨x,hx⟩ := e.exists_hasEigenvector
  obtain ⟨p,a,w⟩ := expansion h hx
  obtain ⟨L,hl⟩ := coefficient μ
  obtain ⟨M,hm⟩ := coefficient (μ+μ)
  refine ⟨μ,L,p,i,⟨x.val,x.property,?_⟩,?_,?_,?_⟩
  · rw [w,map_smul,hl]
    simpa using a
  · intro c
    have nz : μ ≠ 0 := fun e => i (e ▸ Complex.zero_im)
    rw [show (fun _ : ℝ => c) = c • wave 0 by funext; simp [wave],map_smul,hl]
    simp [nz]
  · intro f hf g d
    have j : ∀ v : V, L (D v).val = μ*L v.val := by
      apply decompose h (fun v => L (D v).val = μ*L v.val) _ (by simp)
      · intro a b ea eb
        simp [ea,eb,mul_add]
      intro ν v hv
      have eq := Module.End.mem_eigenspace_iff.mp hv.1
      obtain ⟨_,_,q⟩ := expansion h hv
      rw [eq,Submodule.coe_smul,map_smul,q,map_smul,hl]
      by_cases r : μ = ν <;> simp [r]
    rw [show g = (D ⟨f,hf⟩).val from funext fun t => (d t).unique (h.diff ⟨f,hf⟩ t)]
    exact j ⟨f,hf⟩
  intro f hf g hg efg
  rw [← product h p u hl hm ⟨f,hf⟩ ⟨g,hg⟩]
  refine decompose h (fun v => M v.val = 0) ?_ (by simp) ?_ ⟨f*g,efg⟩
  · intro ν v hv
    have l := u ν (Module.End.hasEigenvalue_of_hasEigenvector hv)
    have z : μ+μ ≠ ν := by
      rintro rfl
      rw [Complex.add_im,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at l
      linarith only [l,abs_pos.mpr i]
    rw [(expansion h hv).2.2,map_smul,hm]
    simp [z]
  intro a b ea eb
  simp [ea,eb]

end Modes
#print axioms Modes.extreme
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

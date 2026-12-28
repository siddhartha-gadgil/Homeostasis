import NetSlowCoreBoundaryCoeff
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Modes
variable {V : Submodule ℂ Signal} {D : Module.End ℂ V}

theorem expansion (h : System D) {μ : ℂ} {f : V} (e : D.HasEigenvector μ f) :
    μ.re = 0 ∧ f.val 0 ≠ 0 ∧ f.val = f.val 0 • wave μ := by
  have eq := Module.End.mem_eigenspace_iff.mp e.1
  have dg (t : ℝ) : HasDerivAt f.val (μ*f.val t) t := by
    have u := h.diff f t
    rw [eq] at u
    exact u
  have w : f.val = f.val 0 • wave μ := by
    funext t
    simpa using affine μ 0 f (by simpa using dg) t
  have n : f.val 0 ≠ 0 := by
    intro z
    rw [z,zero_smul] at w
    exact e.2 (Subtype.ext w)
  exact ⟨pure (h.bound f) dg n,n,w⟩

variable [FiniteDimensional ℂ V]

theorem decompose (h : System D) (P : V → Prop)
    (eigen : ∀ μ f, D.HasEigenvector μ f → P f)
    (zero : P 0) (add : ∀ f g, P f → P g → P (f+g)) (f : V) : P f := by
  have a : f ∈ ⨆ μ, D.maxGenEigenspace μ := by rw [D.iSup_maxGenEigenspace_eq_top]; trivial
  refine Submodule.iSup_induction _ (motive := P) a ?_ zero add
  intro μ g eg
  by_cases z : g = 0
  · exact z.symm ▸ zero
  exact eigen μ g ⟨Module.End.mem_eigenspace_iff.mpr (simple h μ g eg),z⟩

theorem highest (h : System D) (n : ∃ f : V, ∃ t, f.val t ≠ f.val 0) :
    ∃ μ : ℂ, D.HasEigenvalue μ ∧ μ.im ≠ 0 ∧
      ∀ ν, D.HasEigenvalue ν → |ν.im| ≤ |μ.im| := by
  have aux : ∃ ν : ℂ, D.HasEigenvalue ν ∧ ν.im ≠ 0 := by
    by_contra! bad
    obtain ⟨f,t,hf⟩ := n
    apply hf
    refine decompose h (fun g => g.val t = g.val 0) ?_ rfl ?_ f
    · intro μ g eg
      obtain ⟨r,_,w⟩ := expansion h eg
      have z : μ = 0 := Complex.ext r (bad μ (Module.End.hasEigenvalue_of_hasEigenvector eg))
      rw [w,z]
      simp [wave]
    · intro a b ha hb
      change a.val t+b.val t = a.val 0+b.val 0
      rw [ha,hb]
  obtain ⟨ν,e,j⟩ := aux
  have F : Set.Finite {μ | D.HasEigenvalue μ} := D.finite_hasEigenvalue
  obtain ⟨μ,m,u⟩ := F.toFinset.exists_max_image (fun a : ℂ => |a.im|) ⟨ν,F.mem_toFinset.mpr e⟩
  have l (a : ℂ) (ha : D.HasEigenvalue a) : |a.im| ≤ |μ.im| := u a (F.mem_toFinset.mpr ha)
  exact ⟨μ,F.mem_toFinset.mp m,ne_of_apply_ne abs (by rw [abs_zero]; exact (lt_of_lt_of_le (abs_pos.mpr j) (l ν e)).ne'),l⟩

end Modes
#print axioms Modes.highest
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

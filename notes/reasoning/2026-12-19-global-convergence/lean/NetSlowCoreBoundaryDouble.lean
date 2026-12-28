import NetSlowCoreBoundaryExpand
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Modes
variable {V : Submodule ℂ Signal} {D : Module.End ℂ V}

variable {μ : ℂ} {L M : Signal →ₗ[ℂ] ℂ}
open scoped Classical

theorem twice {a b : ℂ} (r : a.re = 0) (s : b.re = 0) (p : μ.re = 0)
    (l : |a.im| ≤ |μ.im|) (u : |b.im| ≤ |μ.im|) :
    μ+μ = a+b ↔ μ = a ∧ μ = b := by
  constructor
  · intro e
    have z := congrArg Complex.im e
    simp only [Complex.add_im] at z
    obtain ⟨l₁,l₂⟩ := abs_le.mp l
    obtain ⟨u₁,u₂⟩ := abs_le.mp u
    constructor
    · apply Complex.ext (p.trans r.symm)
      rcases le_total 0 μ.im with i|i
      · rw [abs_of_nonneg i] at l₂ u₂
        linarith
      rw [abs_of_nonpos i] at l₁ u₁
      linarith
    apply Complex.ext (p.trans s.symm)
    rcases le_total 0 μ.im with i|i
    · rw [abs_of_nonneg i] at l₂ u₂
      linarith
    rw [abs_of_nonpos i] at l₁ u₁
    linarith
  rintro ⟨rfl,rfl⟩
  rfl

variable [FiniteDimensional ℂ V]

theorem product (h : System D) (p : μ.re = 0)
    (top : ∀ a, D.HasEigenvalue a → |a.im| ≤ |μ.im|)
    (hl : ∀ a, L (wave a) = if μ = a then 1 else 0)
    (hm : ∀ a, M (wave a) = if μ+μ = a then 1 else 0)
    (f g : V) : M (f.val*g.val) = L f.val*L g.val := by
  refine decompose h (fun x => M (x.val*g.val) = L x.val*L g.val) ?_ (by simp) ?_ f
  · intro a x hx
    refine decompose h (fun y => M (x.val*y.val) = L x.val*L y.val) ?_ (by simp) ?_ g
    · intro b y hy
      obtain ⟨r,_,e⟩ := expansion h hx
      obtain ⟨s,_,j⟩ := expansion h hy
      have z := twice r s p (top a (Module.End.hasEigenvalue_of_hasEigenvector hx))
        (top b (Module.End.hasEigenvalue_of_hasEigenvector hy))
      have w : wave a * wave b = wave (a+b) := by
        funext t
        simp [wave,add_mul,Complex.exp_add]
      rw [e,j,smul_mul_assoc,mul_smul_comm,w]
      simp only [map_smul,hl,hm,smul_eq_mul,z]
      by_cases i : μ = a <;> by_cases k : μ = b <;> simp [i,k]
    intro u v i j
    simp only [Submodule.coe_add,mul_add,map_add,i,j]
  intro u v i j
  simp only [Submodule.coe_add,add_mul,map_add,i,j]

end Modes
#print axioms Modes.product
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

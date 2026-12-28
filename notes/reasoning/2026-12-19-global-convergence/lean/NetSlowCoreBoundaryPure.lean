import NetSlowCoreBoundaryModes
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Modes

variable {V : Submodule ℂ Signal} {D : Module.End ℂ V}

structure System (D : Module.End ℂ V) : Prop where
  bound : ∀ f : V, bounded f
  diff : ∀ (f : V) (t : ℝ), HasDerivAt (f : Signal) ((D f).val t) t

theorem simple (h : System D) (μ : ℂ) (f : V) (e : f ∈ D.maxGenEigenspace μ) :
    D f = μ • f := by
  obtain ⟨k,hk⟩ := (D.mem_maxGenEigenspace μ f).mp e
  clear e
  induction k generalizing f with
  | zero =>
    simp at hk
    simp [hk]
  | succ k ih =>
    let g := (D - μ • 1) f
    have r : ((D - μ • 1)^k) g = 0 := by rw [pow_succ] at hk; exact hk
    have eg := ih g r
    have dg (t : ℝ) : HasDerivAt (g : Signal) (μ*g.val t) t := by
      have u := h.diff g t
      rw [eg] at u
      exact u
    have w (t : ℝ) : g.val t = g.val 0*wave μ t := by
      simpa using affine μ 0 g (by simpa using dg) t
    have z : g.val 0 = 0 := by
      by_contra n
      refine n (no_chain (h.bound f) (pure (h.bound g) dg n) ?_)
      intro t
      rw [← w]
      have l : μ*f.val t + g.val t = (D f).val t := by
        change μ*f.val t + ((D f).val t-μ*f.val t) = _
        ring
      rw [l]
      exact h.diff f t
    apply sub_eq_zero.mp
    change g = 0
    ext t
    simp [w t,z]

end Modes
#print axioms Modes.simple
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

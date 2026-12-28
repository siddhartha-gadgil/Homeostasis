import NetSlowCoreBoundaryChannelZero
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Modes
variable {z : ℝ → Species} {V : Submodule ℂ Signal}

theorem smaller {μ : ℂ} {L : Signal →ₗ[ℂ] ℂ} {D : Module.End ℂ V}
    (g : System D) (h : Extreme V μ L) :
    ∃ F : Module.End ℂ ↥(V ⊓ LinearMap.ker L), System F := by
  let U := V ⊓ LinearMap.ker L
  let A : U →ₗ[ℂ] V := Submodule.inclusion inf_le_left
  let B := V.subtype.comp (D.comp A)
  have inc (f : U) : B f ∈ U := by
    refine ⟨(D (A f)).property,LinearMap.mem_ker.mpr ?_⟩
    have e := h.deriv f.val f.property.1 (B f) (g.diff (A f))
    rw [e,LinearMap.mem_ker.mp f.property.2,mul_zero]
  exact ⟨B.codRestrict U inc,fun f => g.bound (A f),fun f => g.diff (A f)⟩

theorem stationary {V : Submodule ℂ Signal} [FiniteDimensional ℂ V] {D : Module.End ℂ V}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (dz : ∀ t, HasDerivAt z (velocity k m E R (z t)) t)
    (mem : ∀ i, X z i ∈ V) (g : System D) : ∀ t, z t = z 0 := by
  by_cases n : ∃ f : V, ∃ t, f.val t ≠ f.val 0
  · obtain ⟨μ,L,h⟩ := extreme g n
    obtain ⟨F,hf⟩ := smaller g h
    let U := V ⊓ LinearMap.ker L
    have lt : U < V := by
      refine lt_of_le_not_ge inf_le_left ?_
      obtain ⟨f,u,j⟩ := h.nonzero
      exact fun inc => j (LinearMap.mem_ker.mp (inc u).2)
    let : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le lt.le
    have inc (i) : X z i ∈ U := ⟨mem i,LinearMap.mem_ker.mpr (drop hk hm dz mem g h i)⟩
    exact stationary (V := U) hk hm dz inc hf
  push Not at n
  intro t
  funext i
  exact Complex.ofReal_injective (n ⟨X z i,mem i⟩ t)
termination_by Module.finrank ℂ V
decreasing_by exact Submodule.finrank_lt_finrank_of_lt lt

end Modes
#print axioms Modes.stationary
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

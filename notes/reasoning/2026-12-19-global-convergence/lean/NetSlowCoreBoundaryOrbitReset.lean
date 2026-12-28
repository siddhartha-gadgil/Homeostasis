import NetSlowCoreBoundaryOrbitWeights
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open Envelope
open Hex
namespace OrbitMetric

theorem jump_zero (u : Pair) (r : Fin 8) (v : Species) : minors (impulse r v u) = 0 := by
  ext j
  fin_cases j <;> simp [minors,impulse,coord_scale,Hex.wedge,smul_eq_mul] <;> ring

theorem convex {C : ℝ} (hc : C ∈ Icc 1 4) (u : Pair) (r : Fin 8) (v : Species) (i : Fin 9) :
    ConvexOn ℝ univ (fun t : ℝ => gauge C i (u+t • impulse r v u)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b pa pb e
  simp only [gauge,Function.comp_apply,Hex.expand,jump_zero,smul_zero,add_zero,
    family_line,smul_eq_mul]
  have n := mul_nonneg (mul_nonneg (mul_nonneg pa pb) (sq_nonneg (x-y)))
    (nonneg hc i (mixed u (impulse r v u)))
  rw [show b = 1-a by linarith] at n ⊢
  linarith only [n]

theorem reset {C : ℝ} (hc : C ∈ Icc 1 4) (r : Fin 8) (v : Species) (j : Fin 9)
    (act : ∀ i x, ∃ l, transform i (transform j x) = transform l x)
    (eq : ∀ u, minors (u+impulse r v u) = transform j (minors u)) :
    Reset (gauge C) r v := by
  intro u i
  obtain ⟨l,e⟩ := act i (minors u)
  refine ⟨convex hc u r v i,l,le_of_eq ?_⟩
  simp only [gauge,Function.comp_apply,eq,sizeQ,family,value,e]

end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.reset
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

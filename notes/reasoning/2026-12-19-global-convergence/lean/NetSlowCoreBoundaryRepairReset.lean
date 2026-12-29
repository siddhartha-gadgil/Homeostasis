import NetSlowCoreBoundaryRepairWeights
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
namespace Repair
variable {C b K : ℝ}


variable (P : Op)

theorem convex {C : ℝ} (hc : C ∈ Icc 1 4) (u : Pair) (r : Fin 8) (v : Species) (i : Fin 9) :
    ConvexOn ℝ univ (fun t : ℝ => gauge C P i (u+t • impulse r v u)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b pa pb e
  simp only [gauge,Hex.expand,jump_zero,smul_zero,add_zero,
    map_add,map_smul,family_line,smul_eq_mul]
  have n := mul_nonneg (mul_nonneg (mul_nonneg pa pb) (sq_nonneg (x-y)))
    (nonneg hc 0 (P (tr i (mixed u (impulse r v u)))))
  rw [show b = 1-a by linarith] at n ⊢
  linarith only [n]

theorem reset {C : ℝ} (hc : C ∈ Icc 1 4) (r : Fin 8) (v : Species) (j : Fin 9)
    (act : ∀ i x, ∃ l, transform i (transform j x) = transform l x)
    (eq : ∀ u, minors (u+impulse r v u) = transform j (minors u)) :
    Reset (gauge C P) r v := by
  intro u i
  obtain ⟨l,e⟩ := act i (minors u)
  refine ⟨convex P hc u r v i,l,le_of_eq ?_⟩
  simp only [gauge,eq,tr_apply,e]


end Repair
end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.Repair.reset
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

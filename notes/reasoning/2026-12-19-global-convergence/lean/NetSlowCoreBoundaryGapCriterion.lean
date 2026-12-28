import NetSlowCoreBoundaryGapDual
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
variable {D : Set Robust.Params}

theorem relaxed (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∃ δ > (0:ℝ), ∀ {k : Nine.Rates} {m E R : ℝ} {p : Species} {z : ℝ → Species},
      (k,m,E,R) ∈ D → (m = 0 → Growth.Y k < R) → Growth.PositiveSteady k m E R p →
      envzCons p = ![E,R] → ∀ P : Pair → ℝ, ContDiff ℝ 1 P →
      ∀ (i : Fin 8) (a c : ℝ), 0 ≤ c →
      (∀ u ∈ liftSet k m E R (pool E R), velocity k m E R u.1 ≠ 0 →
        defect k m E R P u + c * (speed k m E R u * deviation i a u.1) <
          c * δ * speed k m E R u) →
      admissible m E R (z 0) → (∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) →
      Tendsto z atTop (𝓝 p) := by
  obtain ⟨δ,pd,g⟩ := uniform_gap hc hv
  refine ⟨δ,pd,?_⟩
  intro k m E R p z hd sup pos total P cp i a c nc neg start der
  by_contra miss
  have fail : Failure k m E R p z := ⟨hv _ hd,sup,pos,total,start,der,miss⟩
  obtain ⟨S,H,μ,law⟩ := necessary_moments fail
  obtain ⟨u,hu,b⟩ := gap_dual H law (g hd fail H law) P cp i a c nc
  exact b.not_gt (neg u ⟨⟨H.minimal.1.1.nonneg _ hu.1,H.minimal.1.1.totals _ hu.1⟩,hu.2⟩
    (H.nonzero _ hu.1))

theorem quadratic_convergence (par : legal (k,m,E,R)) (sup : m = 0 → Growth.Y k < R)
    (pos : Growth.PositiveSteady k m E R p) (total : envzCons p = ![E,R])
    (P : Pair → ℝ) (cp : ContDiff ℝ 1 P) (i : Fin 8) (a c : ℝ) (pc : 0 < c)
    (neg : ∀ u ∈ liftSet k m E R (pool E R), velocity k m E R u.1 ≠ 0 →
      defect k m E R P u + c * (speed k m E R u * deviation i a u.1) ≤ 0)
    (start : admissible m E R (z 0))
    (der : ∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) :
    Tendsto z atTop (𝓝 p) := by
  obtain ⟨δ,pd,g⟩ := relaxed (D := {(k,m,E,R)}) isCompact_singleton (by simpa using par)
  apply g (mem_singleton _) sup pos total P cp i a c pc.le _ start der
  intro u hu n
  exact (neg u hu n).trans_lt (mul_pos (mul_pos pc pd) (size_pos n))

end Rim
#print axioms Rim.relaxed
#print axioms Rim.quadratic_convergence
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

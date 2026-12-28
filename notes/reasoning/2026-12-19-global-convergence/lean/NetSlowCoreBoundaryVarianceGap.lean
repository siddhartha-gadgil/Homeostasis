import NetSlowCoreBoundaryVariance
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Eight
open MeasureTheory Sensor
variable {D : Set Robust.Params} {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
  {φ : ℝ → C(pool E R,pool E R)}

def variance (μ : Measure (pool E R)) (i : Fin 8) :=
  ∫ x, (x.val i - ∫ y, y.val i ∂μ)^2 ∂μ

theorem gap (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∃ δ > (0:ℝ), ∀ {k : Nine.Rates} {m E R : ℝ} {μ : Measure (pool E R)}
      [IsProbabilityMeasure μ] {φ : ℝ → C(pool E R,pool E R)}, (k,m,E,R) ∈ D →
        Law k m μ φ → (∀ᵐ x ∂μ, velocity k m E R x.val ≠ 0) → ∀ i, δ ≤ variance μ i := by
  obtain ⟨δ,pos,g⟩ := weighted_gap hc hv
  refine ⟨δ,pos,?_⟩
  intro k m E R μ inst φ hd h n i
  have eq : μ.real (moving k m E R) = 1 := by
    rw [measureReal_def,show μ (moving k m E R) = 1 from
      (measure_congr (ae_eq_univ.mpr n)).trans measure_univ,ENNReal.toReal_one]
  have e := g hd h i (∫ y, y.val i ∂μ)
  rw [eq,mul_one] at e
  exact e

end Eight
#print axioms Eight.gap
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

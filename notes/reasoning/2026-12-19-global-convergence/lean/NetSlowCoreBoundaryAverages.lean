import NetSlowCoreBoundaryOccupation
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Occupation
open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] (a : ℝ → X)

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

def stationary (μ : Measure X) : Prop :=
  ∀ g : C(X,ℝ), (∃ f : ℝ → ℝ, ∃ B : ℝ, ∀ t ≥ 0,
    HasDerivAt f (g (a t)) t ∧ |f t| ≤ B) → ∫ x, g x ∂μ = 0

theorem signed (g : C(X,ℝ)) (f : ℝ → ℝ) (B : ℝ)
    (h : ∀ t ≥ 0, HasDerivAt f (g (a t)) t ∧ B ≤ f t) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ stationary a μ ∧ 0 ≤ ∫ x, g x ∂μ := by
  obtain ⟨μ,pr,le⟩ := probability a
  have lower (w : C(X,ℝ)) (r : ℝ → ℝ) (C : ℝ)
      (j : ∀ t ≥ 0, HasDerivAt r (w (a t)) t ∧ C ≤ r t) :
      0 ≤ ∫ x, w x ∂μ := by
    have u := le (-w) ⟨-r,-C,fun t ht => ⟨(j t ht).1.neg,neg_le_neg (j t ht).2⟩⟩
    simpa only [neg_apply,integral_neg,neg_nonpos] using u
  refine ⟨μ,pr,?_,lower g f B h⟩
  rintro w ⟨r,C,j⟩
  exact le_antisymm (le w ⟨r,C,fun t ht =>
    ⟨(j t ht).1,(abs_le.mp (j t ht).2).2⟩⟩)
    (lower w r (-C) fun t ht => ⟨(j t ht).1,(abs_le.mp (j t ht).2).1⟩)

end Occupation
#print axioms Occupation.signed
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

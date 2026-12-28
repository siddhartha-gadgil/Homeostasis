import NetSlowCoreBoundaryClockMeasure
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Occupation
open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] (a : ℝ → X)

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem moments (D : C(X,ℝ)) (pd : ∀ x, 0 < D x)
    (g : C(X,ℝ)) (f : ℝ → ℝ)
    (h : ∀ t ≥ 0, HasDerivAt f (g (a t)) t ∧ 0 ≤ f t) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ (0 ≤ ∫ x, D x * g x ∂μ) ∧
      ∀ P W : C(X,ℝ), (∀ t, HasDerivAt (P ∘ a) (W (a t) / D (a t)) t) →
        ∫ x, W x ∂μ = 0 := by
  obtain ⟨μ,pr,le⟩ := weighted a D pd
  have lower (w : C(X,ℝ)) (r : ℝ → ℝ) (C : ℝ)
      (j : ∀ t ≥ 0, HasDerivAt r (w (a t)) t ∧ C ≤ r t) :
      0 ≤ ∫ x, D x * w x ∂μ := by
    have u := le (-w) ⟨-r,-C,fun t ht => ⟨(j t ht).1.neg,neg_le_neg (j t ht).2⟩⟩
    simpa only [neg_apply,mul_neg,integral_neg,neg_nonpos] using u
  refine ⟨μ,pr,lower g f 0 h,?_⟩
  intro P W d
  let w : C(X,ℝ) := ⟨fun x => W x / D x,W.continuous.div D.continuous (fun x => (pd x).ne')⟩
  have b (t : ℝ) : |(P ∘ a) t| ≤ ‖P‖ := P.norm_coe_le_norm (a t)
  have e (x : X) : D x * w x = W x := mul_div_cancel₀ _ (pd x).ne'
  have j := le_antisymm (le w ⟨P ∘ a,‖P‖,fun t _ => ⟨d t,(abs_le.mp (b t)).2⟩⟩)
    (lower w (P ∘ a) (-‖P‖) fun t _ => ⟨d t,(abs_le.mp (b t)).1⟩)
  simpa only [e] using j

end Occupation
#print axioms Occupation.moments
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

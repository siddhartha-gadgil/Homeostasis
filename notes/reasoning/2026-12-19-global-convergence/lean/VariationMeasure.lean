import VariationQuadratic
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

theorem last_measure (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (bad : ¬Robust.good (k,m,E,R)) :
    ∃ M p T, m ≤ M ∧ ¬Robust.good (k,M,E,R) ∧
      Growth.PositiveSteady k M E R p ∧ Minimal (invariant k M E R) T ∧
      (∀ x ∈ T, velocity k M E R x ≠ 0) ∧ T ⊆ closure (basin k M E R p) ∧
      Disjoint T (basin k M E R p) ∧ (∀ n > M, Robust.good (k,n,E,R)) ∧
      ∀ d : Projection, ∃ μ : Measure (d.normals k M E R T), IsProbabilityMeasure μ ∧
        ∀ w : Species → ℝ, ContDiff ℝ 1 w → ∀ v : Species, envzCons v = 0 →
          ∫ u, Projection.rate k M E R w v u.val ∂μ = 0 := by
  obtain ⟨M,p,T,mm,fail,eq,min,no,sub,dis,above,_,all⟩ := fixed_obstruction hk hm he hr bad
  exact ⟨M,p,T,mm,fail,eq,min,no,sub,dis,above,fun d => d.quadratic min.1 all⟩

#print axioms has_projection
#print axioms last_measure
end
end GlobalEnvZ.Variation

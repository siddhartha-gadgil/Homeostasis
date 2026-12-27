import VariationSupport
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

theorem last_full (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (bad : ¬Robust.good (k,m,E,R)) :
    ∃ M p T, m ≤ M ∧ ¬Robust.good (k,M,E,R) ∧
      Growth.PositiveSteady k M E R p ∧ Minimal (invariant k M E R) T ∧
      (∀ x ∈ T, velocity k M E R x ≠ 0) ∧ T ⊆ closure (basin k M E R p) ∧
      Disjoint T (basin k M E R p) ∧ (∀ n > M, Robust.good (k,n,E,R)) ∧
      ∀ d : Projection, ∃ μ : Measure (d.normals k M E R T), IsProbabilityMeasure μ ∧
        d.base μ = T ∧
        ∀ w : Species → ℝ, ContDiff ℝ 1 w → ∀ v : Species, envzCons v = 0 →
          ∫ u, Projection.rate k M E R w v u.val ∂μ = 0 := by
  obtain ⟨M,p,T,mm,fail,eq,min,no,sub,dis,above,_,_⟩ := fixed_obstruction hk hm he hr bad
  have hp := hm.trans_le mm
  obtain ⟨q⟩ := model k E R (region_compact M E R)
  obtain ⟨x,z,a⟩ := q.adjoint hk hp he hr min.1 no above
  refine ⟨M,p,T,mm,fail,eq,min,no,sub,dis,above,fun d => ?_⟩
  obtain ⟨μ,prob,b⟩ := d.simultaneous q hp min.1 a (q.restriction hk hp he hr min.1 no a)
  refine ⟨μ,prob,d.base_eq q hk hp he hr min no b,?_⟩
  intro w hw v hv
  let g : C(d.normals k M E R T,ℝ) :=
    ⟨fun u => Projection.rate k M E R w v u.val,
      (Projection.rate_cont k M E R hw v).comp continuous_subtypeVal⟩
  refine b g (d.extend q hp min.1 ⟨Projection.energy w v,Projection.energy_test hw hv,?_⟩)
  intro u _ hz _
  exact (Projection.rate_eq k M E R hw v u).trans (d.scaled_rate k M E R w hv u hz)

#print axioms last_full
end
end GlobalEnvZ.Variation

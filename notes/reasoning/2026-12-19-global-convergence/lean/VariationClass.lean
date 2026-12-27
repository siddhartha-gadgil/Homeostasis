import VariationRestriction
open LeanTheory.CRN.Design
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

theorem last_class (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    {b : ℝ} (hb : R ≤ b) (bad : ¬series (k,m,R)) :
    ∃ M r E p T, m ≤ M ∧ 0 < r ∧ r ≤ b ∧ 0 < E ∧
      Growth.PositiveSteady k M E r p ∧ Minimal (invariant k M E r) T ∧
      (∀ x ∈ T, velocity k M E r x ≠ 0) ∧ T ⊆ closure (basin k M E r p) ∧
      Disjoint T (basin k M E r p) ∧
      (∀ n > M, ∀ z : ℝ, 0 < z → z ≤ b → series (k,n,z)) ∧
      Nonempty (Model k E r (region M E r)) ∧
      ∀ q : Model k E r (region M E r),
        (∃ x v τ, q.NormalChain T x v τ ∧ ∀ i, envzCons (v i) = 0) ∧
        (∃ y z, q.Adjoint T y z ∧ ∃ v, envzCons v = 0 ∧ z 0 v ≠ 0) := by
  obtain ⟨M,r,E,p,T,hM,hz,rb,he,hp,min,no,sub,dis,above,models,pair⟩ :=
    last_pair hk hm hr hb bad
  refine ⟨M,r,E,p,T,hM,hz,rb,he,hp,min,no,sub,dis,above,models,fun q => ?_⟩
  obtain ⟨⟨x,v,τ,a⟩,⟨y,z,b⟩⟩ := pair q
  exact ⟨⟨x,v,τ,a,q.class_tangent hk (hm.trans_le hM) he hz min.1 no a⟩,
    ⟨y,z,b,q.restriction hk (hm.trans_le hM) he hz min.1 no b⟩⟩

#print axioms last_class
end
end GlobalEnvZ.Variation

import VariationAllTime
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

theorem last_entire (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    {b : ℝ} (hb : R ≤ b) (bad : ¬series (k,m,R)) :
    ∃ M r E p T, m ≤ M ∧ 0 < r ∧ r ≤ b ∧ 0 < E ∧
      Growth.PositiveSteady k M E r p ∧ Minimal (invariant k M E r) T ∧
      (∀ x ∈ T, velocity k M E r x ≠ 0) ∧ T ⊆ closure (basin k M E r p) ∧
      Disjoint T (basin k M E r p) ∧
      (∀ n > M, ∀ z : ℝ, 0 < z → z ≤ b → series (k,n,z)) ∧
      ∃ y z, WholeAdjoint k M E r T y z := by
  obtain ⟨M,r,E,p,T,hM,hz,rb,he,hp,min,no,sub,dis,above,models,pair⟩ :=
    last_pair hk hm hr hb bad
  obtain ⟨q⟩ := models
  obtain ⟨x,z,a⟩ := (pair q).2
  exact ⟨M,r,E,p,T,hM,hz,rb,he,hp,min,no,sub,dis,above,_,_,
    q.whole hk (hm.trans_le hM) he hz min.1 no a⟩

#print axioms last_entire
end
end GlobalEnvZ.Variation

import VariationAdjoint
import VariationLast
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

theorem last_pair (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    {b : ℝ} (hb : R ≤ b) (bad : ¬series (k,m,R)) :
    ∃ M r E p T, m ≤ M ∧ 0 < r ∧ r ≤ b ∧ 0 < E ∧
      Growth.PositiveSteady k M E r p ∧ Minimal (invariant k M E r) T ∧
      (∀ x ∈ T, velocity k M E r x ≠ 0) ∧ T ⊆ closure (basin k M E r p) ∧
      Disjoint T (basin k M E r p) ∧
      (∀ n > M, ∀ z : ℝ, 0 < z → z ≤ b → series (k,n,z)) ∧
      Nonempty (Model k E r (region M E r)) ∧
      ∀ q : Model k E r (region M E r),
        (∃ x v τ, q.NormalChain T x v τ) ∧ (∃ y z, q.Adjoint T y z) := by
  obtain ⟨M,r,E,p,T,hM,hz,rb,he,hp,min,no,sub,dis,above,models,normal⟩ :=
    last_normal hk hm hr hb bad
  refine ⟨M,r,E,p,T,hM,hz,rb,he,hp,min,no,sub,dis,above,
    models,fun q => ⟨normal q,?_⟩⟩
  exact q.adjoint hk (hm.trans_le hM) he hz min.1 no
    (fun n hn => (above n hn r hz rb).2 E he)

#print axioms last_pair
end
end GlobalEnvZ.Variation

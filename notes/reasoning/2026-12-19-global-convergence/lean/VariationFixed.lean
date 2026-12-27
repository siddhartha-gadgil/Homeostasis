import VariationCritical
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

theorem fixed_last (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (bad : ¬Robust.good (k,m,E,R)) :
    ∃ M ≥ m, ¬Robust.good (k,M,E,R) ∧ ∀ n > M, Robust.good (k,n,E,R) := by
  obtain ⟨B,_,_,mb,_,_,_,_,above⟩ := last_failure hk hm hr le_rfl
    (fun a => bad (a.2 E he))
  let K := Icc m B ∩ (fun n => (k,n,E,R)) ⁻¹' {p | Robust.valid p ∧ Robust.good p}ᶜ
  have c : IsCompact K := isCompact_Icc.inter_right
    (Robust.open_stability.isClosed_compl.preimage (by fun_prop))
  have mem : m ∈ K := ⟨⟨le_rfl,mb⟩,fun a => bad a.2⟩
  obtain ⟨M,⟨⟨mm,_⟩,out⟩,top⟩ := c.exists_isMaxOn ⟨m,mem⟩ continuous_id.continuousOn
  refine ⟨M,mm,fun g => out ⟨⟨hk,hm.trans_le mm,he,hr⟩,g⟩,?_⟩
  intro n hn
  rcases lt_or_ge B n with bn | nb
  · exact (above n bn R hr le_rfl).2 E he
  by_contra h
  have u : n ∈ K := ⟨⟨mm.trans hn.le,nb⟩,fun a => h a.2⟩
  exact hn.not_ge (top u)

theorem fixed_obstruction (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (bad : ¬Robust.good (k,m,E,R)) :
    ∃ M p T, m ≤ M ∧ ¬Robust.good (k,M,E,R) ∧ Growth.PositiveSteady k M E R p ∧
      Minimal (invariant k M E R) T ∧ (∀ x ∈ T, velocity k M E R x ≠ 0) ∧
      T ⊆ closure (basin k M E R p) ∧ Disjoint T (basin k M E R p) ∧
      (∀ n > M, Robust.good (k,n,E,R)) ∧
      (∃ y z, WholeAdjoint k M E R T y z) ∧
      (∀ F, Test F → CriticalPoint k M E R T F) := by
  obtain ⟨M,mm,fail,above⟩ := fixed_last hk hm he hr bad
  have hp := hm.trans_le mm
  obtain ⟨p,eq⟩ := Growth.equilibrium_exists hk hp he hr
  obtain ⟨T,min,no,sub,dis⟩ := obstruction hk hp he hr eq fail
  obtain ⟨q⟩ := model k E R (region_compact M E R)
  obtain ⟨x,z,a⟩ := q.adjoint hk hp he hr min.1 no above
  exact ⟨M,p,T,mm,fail,eq,min,no,sub,dis,above,⟨_,_,q.whole hk hp he hr min.1 no a⟩,
    fun _ hf => q.stationary hp min.1 a (q.restriction hk hp he hr min.1 no a) hf⟩

#print axioms fixed_obstruction

/-- A scalar test for each remaining growth rate, at the original doses. -/
theorem global_of_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (cert : ∀ M ≥ m, Robust.good (k,M,E,R) ∨
      ∃ F, Test F ∧ ∀ (x : Species) (z : Covector Species),
        (∀ i, 0 < x i) → envzCons x = ![E,R] → velocity k M E R x ≠ 0 →
        sensitive z → z (velocity k M E R x) = 0 →
        fderiv ℝ F (x,z) (coupled k M E R (x,z)) ≠ 0) :
    Robust.good (k,m,E,R) := by
  by_contra bad
  obtain ⟨M,_,T,mm,fail,_,min,no,_,_,_,_,all⟩ := fixed_obstruction hk hm he hr bad
  have hp := hm.trans_le mm
  rcases cert M mm with g | ⟨F,hf,d⟩
  · exact fail g
  obtain ⟨⟨x,z⟩,hx,s,o,e⟩ := all F hf
  exact d x z (positive hk hp he hr min.1.1 x hx) (min.1.1.totals _ hx) (no _ hx) s o e

#print axioms global_of_test
end

end GlobalEnvZ.Variation

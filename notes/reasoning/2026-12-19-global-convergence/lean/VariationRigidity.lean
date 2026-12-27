import VariationFull
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Projection
variable (d : Projection)

theorem rigidity (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : Minimal (invariant k m E R) S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (above : ∀ n > m, Robust.good (k,n,E,R)) (x : Species) (hx : x ∈ S) :
    ∃ u : d.normals k m E R S, u.val.1 = x ∧
      ∀ g ∈ d.gradients h.1, 0 ≤ g → g u = 0 := by
  let := isCompact_iff_compactSpace.mp (d.compact (k := k) (m := m) (E := E) (R := R) h.1.1.compact)
  obtain ⟨q⟩ := model k E R (region_compact m E R)
  obtain ⟨y,z,a⟩ := q.adjoint hk hm he hr h.1 no above
  obtain ⟨μ,prob,b⟩ := d.simultaneous q hm h.1 a (q.restriction hk hm he hr h.1 no a)
  have mem : x ∈ d.base μ := by rwa [d.base_eq q hk hm he hr h no b]
  obtain ⟨u,hu,rfl⟩ := mem
  refine ⟨u,rfl,?_⟩
  intro g hg nn
  have ae := (integral_eq_zero_iff_of_nonneg nn
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
    (b g (d.extend q hm h.1 hg))
  exact Measure.support_subset_of_isClosed (isClosed_eq g.continuous continuous_const) ae hu

#print axioms rigidity

end Projection

/-- Different tests can certify different directions at just one point of each minimal set. -/
theorem global_of_nonnegative (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (cert : ∀ M ≥ m, Robust.good (k,M,E,R) ∨
      ∀ (S : Set Species) (h : Minimal (invariant k M E R) S),
        (∀ x ∈ S, velocity k M E R x ≠ 0) →
        ∃ (d : Projection) (x : Species), x ∈ S ∧
          ∀ u : d.normals k M E R S, u.val.1 = x →
            ∃ g ∈ d.gradients h.1, 0 ≤ g ∧ 0 < g u) :
    Robust.good (k,m,E,R) := by
  by_contra bad
  obtain ⟨M,_,T,mm,fail,_,min,no,_,_,above,_,_⟩ := fixed_obstruction hk hm he hr bad
  obtain ⟨d,x,hx,c⟩ := (cert M mm).resolve_left fail T min no
  obtain ⟨u,eq,zero⟩ := d.rigidity hk (hm.trans_le mm) he hr min no above x hx
  obtain ⟨g,hg,nn,pos⟩ := c u eq
  exact pos.ne' (zero g hg nn)

#print axioms global_of_nonnegative
end
end GlobalEnvZ.Variation

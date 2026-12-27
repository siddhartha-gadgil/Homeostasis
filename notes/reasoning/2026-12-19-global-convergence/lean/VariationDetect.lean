import VariationChannel
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding

theorem transfer_detected (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (q : Model k E R (region m E R)) {x : ℤ → Species} {z : ℤ → Covector Species}
    (a : q.Adjoint S x z) :
    ∃ t : ℝ, q.pull (x 0) (z 0) t (C-U) ≠ 0 := by
  by_contra! tr
  let u := (x 0,z 0)
  obtain ⟨c,all⟩ := q.compact_hull hm h a
  have hide : q.hull u ⊆ {v : Bundle | v.2 (C-U) = 0} := by
    apply closure_minimal _ (isClosed_eq (by fun_prop) continuous_const)
    rintro _ ⟨t,rfl⟩
    exact tr t
  have nz := q.restriction hk hm he hr h no a
  have b := (increase hk hm he hr h q (u := u) (a.2 0).1 nz tr).1
  obtain ⟨v,hv,mx⟩ := c.exists_isMaxOn ⟨u,q.origin u⟩
    (((gauge_form has_projection.some k).1.comp continuous_snd).continuousOn)
  have pv : 0 < gauge k v.2 := b.trans_le (mx (q.origin u))
  have ne : sensitive v.2 := by
    obtain ⟨w,hw,eq⟩ := attains k v.2
    refine ⟨w,?_,fun z => ?_⟩
    · rcases hw with h|h|h <;> change w = _ at h <;> subst w <;> simp [P,Q,W]
    simp [eq,z] at pv
  have gt := (increase hk hm he hr h q (u := v) (all v hv).1 ne
    (fun t => hide (q.stays u hv t))).2
  exact gt.not_ge (mx (q.stays u hv 1))

#print axioms transfer_detected
end Binding
end
end GlobalEnvZ.Variation

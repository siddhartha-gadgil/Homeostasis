import VariationRemoval
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding
namespace Removal

theorem removal_form (d : Projection) : d.Form (fun z => (z (H-A))^2) := by
  refine ⟨by fun_prop,fun z => ?_,fun a z => ?_⟩
  · simp only [d.cut_apply _ (show envzCons (H-A) = 0 by simp)]
  simp [mul_pow]

theorem removal_positive (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (q : Model k E R (region m E R))
    {d : Projection} {μ : Measure (d.normals k m E R S)} [IsProbabilityMeasure μ]
    (ann : ∀ g ∈ d.temporal q h, ∫ x, g x ∂μ = 0) (f : fast k m) :
    0 < ∫ u, (u.val.2 (H-A))^2 ∂μ := by
  obtain ⟨c,θ,cp,hc,th,e,b⟩ := scale hk hm f
  exact channel_positive hk hm he hr h no q ann (H-A) (removal_form d)
    (energy c) (energy_form d c)
    (fun _ hu ne rm => (increase hk hm he hr h q hu ne rm cp hc th e b).2)

theorem detected (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (q : Model k E R (region m E R)) {x : ℤ → Species} {z : ℤ → Covector Species}
    (a : q.Adjoint S x z) (f : fast k m) :
    ∃ t : ℝ, q.pull (x 0) (z 0) t (H-A) ≠ 0 := by
  by_contra! rm
  let u := (x 0,z 0)
  obtain ⟨c,θ,cp,hc,th,e,b⟩ := scale hk hm f
  obtain ⟨compact,all⟩ := q.compact_hull hm h a
  have hide : q.hull u ⊆ {v : Bundle | v.2 (H-A) = 0} := by
    apply closure_minimal _ (isClosed_eq (by fun_prop) continuous_const)
    rintro _ ⟨t,rfl⟩
    exact rm t
  have nz := q.restriction hk hm he hr h no a
  have p0 := (increase hk hm he hr h q (u := u) (a.2 0).1 nz rm cp hc th e b).1
  obtain ⟨v,hv,mx⟩ := compact.exists_isMaxOn ⟨u,q.origin u⟩
    (((energy_form has_projection.some c).1.comp continuous_snd).continuousOn)
  have pv : 0 < energy c v.2 := (pow_pos p0 2).trans_le (mx (q.origin u))
  have ne : sensitive v.2 := by
    by_contra bad
    obtain ⟨d⟩ := has_projection
    have ez : d.cut v.2 = 0 := by
      apply ContinuousLinearMap.ext
      intro w
      exact Classical.byContradiction fun p => bad ⟨d.P w,d.into w,p⟩
    rw [← (energy_form d c).2.1,ez] at pv
    simp [energy,total] at pv
  have gt := (increase hk hm he hr h q (u := v) (all v hv).1 ne
    (fun t => hide (q.stays u hv t)) cp hc th e b).2
  exact gt.not_ge (mx (q.stays u hv 1))

#print axioms removal_positive
#print axioms detected

end Removal
end Binding
end
end GlobalEnvZ.Variation

import VariationSlowGrowth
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

def admissible (k : Nine.Rates) (m : ℝ) := fast k m ∨ slow k m

theorem increasing_form (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (q : Model k E R (region m E R)) (f : admissible k m) :
    ∃ G : Covector Species → ℝ, (∀ d : Projection, d.Form G) ∧
      ∀ u : Bundle, u.1 ∈ S → sensitive u.2 → (∀ t, (q.liftFlow t u).2 (H-A) = 0) →
        0 < G u.2 ∧ G u.2 < G (q.liftFlow 1 u).2 := by
  by_cases a : fast k m
  · obtain ⟨c,θ,cp,hc,th,e,b⟩ := scale hk hm a
    refine ⟨energy c,fun d => energy_form d c,fun u hu ne rm => ?_⟩
    have v := increase hk hm he hr h q hu ne rm cp hc th e b
    exact ⟨pow_pos v.1 2,v.2⟩
  have le : k 0/k 10 ≤ 1 := by
    rw [div_le_one (hk 10)]
    by_contra! high
    exact a ((mul_nonpos_of_nonneg_of_nonpos (hk 7).le (sub_nonpos.mpr high.le)).trans_lt
      (mul_pos (add_pos (hk 0) hm) (hk 10)))
  refine ⟨massSq (k 0/k 10),fun d => mass_form d _,fun u hu ne rm => ?_⟩
  have v := slow_increase hk hm he hr h q hu ne rm le (f.resolve_left a)
  exact ⟨pow_pos v.1 2,v.2⟩

theorem removal_positive (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (q : Model k E R (region m E R))
    {d : Projection} {μ : Measure (d.normals k m E R S)} [IsProbabilityMeasure μ]
    (ann : ∀ g ∈ d.temporal q h, ∫ x, g x ∂μ = 0) (f : admissible k m) :
    0 < ∫ u, (u.val.2 (H-A))^2 ∂μ := by
  obtain ⟨G,form,up⟩ := increasing_form hk hm he hr h q f
  exact channel_positive hk hm he hr h no q ann (H-A) (removal_form d)
    G (form d) (fun u hu ne rm => (up u hu ne rm).2)

theorem detected (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (q : Model k E R (region m E R)) {x : ℤ → Species} {z : ℤ → Covector Species}
    (a : q.Adjoint S x z) (f : admissible k m) :
    ∃ t : ℝ, q.pull (x 0) (z 0) t (H-A) ≠ 0 := by
  by_contra! rm
  let u := (x 0,z 0)
  obtain ⟨G,form,up⟩ := increasing_form hk hm he hr h q f
  obtain ⟨compact,all⟩ := q.compact_hull hm h a
  have hide : q.hull u ⊆ {v : Bundle | v.2 (H-A) = 0} := by
    apply closure_minimal _ (isClosed_eq (by fun_prop) continuous_const)
    rintro _ ⟨t,rfl⟩
    exact rm t
  have nz := q.restriction hk hm he hr h no a
  have p0 := (up u (a.2 0).1 nz rm).1
  obtain ⟨v,hv,mx⟩ := compact.exists_isMaxOn ⟨u,q.origin u⟩
    (((form has_projection.some).1.comp continuous_snd).continuousOn)
  have pv : 0 < G v.2 := p0.trans_le (mx (q.origin u))
  have ne : sensitive v.2 := by
    by_contra bad
    obtain ⟨d⟩ := has_projection
    have ez : d.cut v.2 = 0 := by
      apply ContinuousLinearMap.ext
      intro w
      exact Classical.byContradiction fun p => bad ⟨d.P w,d.into w,p⟩
    rw [← (form d).2.1,ez] at pv
    have z : G 0 = 0 := by simpa using (form d).2.2 0 0
    exact pv.ne (z.symm)
  have gt := (up v (all v hv).1 ne (fun t => hide (q.stays u hv t))).2
  exact gt.not_ge (mx (q.stays u hv 1))

#print axioms removal_positive
#print axioms detected

end Removal
end Binding
end
end GlobalEnvZ.Variation

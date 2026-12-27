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

def admissible (k : Nine.Rates) (m : ℝ) :=
  1 < k 0/k 10 + (k 0+m)/k 7 + (k 3+k 4+m)/k 2

theorem fast_iff (hk : ∀ i, 0 < k i) :
    fast k m ↔ 1 < k 0/k 10 + (k 0+m)/k 7 := by
  unfold fast
  have h := hk 10
  have jh := hk 7
  field_simp
  constructor <;> intro h' <;> linarith only [h']

theorem extends_cases (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (f : fast k m ∨ slow k m) : admissible k m := by
  unfold admissible
  rcases f with h|h
  · exact ((fast_iff hk).mp h).trans (lt_add_of_pos_right _
      (div_pos (add_pos (add_pos (hk 3) (hk 4)) hm) (hk 2)))
  have b := (lt_div_iff₀ (hk 2)).mpr h
  linarith only [b,div_pos (add_pos (hk 0) hm) (hk 7)]

theorem admissible_mono (hk : ∀ i, 0 < k i) {M : ℝ} (le : m ≤ M)
    (f : admissible k m) : admissible k M :=
  lt_of_lt_of_le f (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add le_rfl le) (hk 7).le)) (div_le_div_of_nonneg_right
    (add_le_add le_rfl le) (hk 2).le))

theorem separation (a : k 0 = 1) (o : k 10 = 4) (t : k 7 = 4)
    (c : k 2 = 6) (d : k 3 = 1) (f : k 4 = 1) :
    admissible k (1/2) ∧ ¬fast k (1/2) ∧ ¬slow k (1/2) := by
  norm_num [admissible,fast,slow,a,o,t,c,d,f]

#print axioms extends_cases
#print axioms admissible_mono
#print axioms separation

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
  have le := le_of_not_gt (mt (fast_iff hk).mpr a)
  unfold admissible at f
  have b : max 0 (1-k 0/k 10-(k 3+k 4+m)/k 2) < (k 0+m)/k 7 :=
    max_lt (div_pos (add_pos (hk 0) hm) (hk 7)) (by linarith only [f])
  obtain ⟨c,lo,hi⟩ := exists_between b
  obtain ⟨cp,cl⟩ := max_lt_iff.mp lo
  have al : k 0/k 10+c ≤ 1 := by linarith only [le,hi]
  have margin := (lt_div_iff₀ (hk 7)).mp hi
  rw [mul_comm] at margin
  have bound : (1-(k 0/k 10+c))*k 2 < k 3+k 4+m :=
    (lt_div_iff₀ (hk 2)).mp (by linarith only [cl])
  refine ⟨massSq (k 0/k 10) c,fun d => mass_form d _ _,fun u hu ne rm => ?_⟩
  have v := slow_increase hk hm he hr h q hu ne rm c cp.le al margin bound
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

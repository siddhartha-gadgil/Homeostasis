import VariationLocal
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Transverse

theorem full (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : Minimal (invariant k m E R) S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (stable : ∀ n > m, Robust.good (k,n,E,R)) :
    ∃ μ : Measure (sectionSet k m E R S), IsProbabilityMeasure μ ∧ base μ = S ∧
      (∀ g ∈ gradients h.1 no, ∫ u, g u ∂μ = 0) ∧
      (∀ a : Species → ℝ, Continuous a → (∀ y, 0 ≤ a y) →
        ∀ x ∈ S, Total.output (velocity k m E R x) ≠ 0 → 0 < a x →
          0 < ∫ u, a u.val.1 * score k m E R u.val ∂μ) ∧
      0 < ∫ u, score k m E R u.val ∂μ := by
  obtain ⟨q⟩ := model k E R (region_compact m E R)
  obtain ⟨μ,pr,b⟩ := simultaneous q hk hm he hr h.1 no stable
  refine ⟨μ,pr,base_eq q hm h no b,fun g hg => b g (extend q hm h.1 no hg),
    fun _ ca nn _ hx nz ax => local_positive q hk hm he hr h no b ca nn hx nz ax,?_⟩
  obtain ⟨x,hx,nz⟩ := moving hk hm he h.1 no
  simpa using local_positive q hk hm he hr h no b (continuous_const (y := (1:ℝ)))
    (fun _ => zero_le_one) hx nz zero_lt_one

def covered (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (u : sectionSet k m E R S) := ∃ g ∈ gradients h no, 0 ≤ g ∧ 0 < g u

theorem global_of_readouts (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (cert : ∀ M ≥ m, Robust.good (k,M,E,R) ∨
      ∀ (T : Set Species) (h : Minimal (invariant k M E R) T)
        (no : ∀ x ∈ T, velocity k M E R x ≠ 0),
        (∃ x ∈ T, ∀ u : sectionSet k M E R T, u.val.1 = x → covered h.1 no u) ∨
        (∃ x ∈ T, Total.output (velocity k M E R x) ≠ 0 ∧
          ∃ U ∈ 𝓝 x, ∀ u : sectionSet k M E R T, u.val.1 ∈ U →
            0 < score k M E R u.val → covered h.1 no u)) :
    Robust.good (k,m,E,R) := by
  by_contra bad
  obtain ⟨M,_,T,mm,fail,_,min,no,_,_,above,_⟩ := fixed_obstruction hk hm he hr bad
  let := isCompact_iff_compactSpace.mp (compact (k := k) (m := M) (E := E) (R := R) min.1.1.compact)
  obtain ⟨μ,pr,base',ann,loc,_⟩ := full hk (hm.trans_le mm) he hr min no above
  have avoid (u : sectionSet k M E R T) (hu : u ∈ μ.support) : ¬covered min.1 no u := by
    rintro ⟨g,hg,nn,pos⟩
    have ae := (integral_eq_zero_iff_of_nonneg nn
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp (ann g hg)
    exact pos.ne' (Measure.support_subset_of_isClosed (isClosed_eq g.continuous continuous_const) ae hu)
  rcases (cert M mm).resolve_left fail T min no with ⟨x,hx,c⟩ | ⟨x,hx,nz,U,hU,c⟩
  · obtain ⟨u,hu,e⟩ := (show x ∈ base μ by rwa [base'])
    exact avoid u hu (c u e)
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp hU
  let a := fun y => max (r-dist y x) 0
  have pos := loc a (by unfold a; fun_prop) (fun _ => le_max_right _ _) x hx nz
    (by simpa [a] using rp)
  apply pos.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.support_mem_ae (μ := μ)] with u hu
  by_cases e : dist u.val.1 x < r
  · have b := not_lt.mp (fun lt => avoid u hu (c u (sub e) lt))
    exact mul_eq_zero_of_right _ (le_antisymm b (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  exact mul_eq_zero_of_left (max_eq_right (sub_nonpos.mpr (le_of_not_gt e))) _

#print axioms full
#print axioms global_of_readouts
end Transverse
end
end GlobalEnvZ.Variation

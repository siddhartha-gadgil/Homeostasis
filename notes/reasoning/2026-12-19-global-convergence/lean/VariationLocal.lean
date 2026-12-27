import VariationReporter
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Transverse
variable (q : Model k E R (region m E R))

theorem local_positive (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : Minimal (invariant k m E R) S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    {μ : Measure (sectionSet k m E R S)} [IsProbabilityMeasure μ]
    (ann : ∀ g ∈ temporal q h.1 no, ∫ u, g u ∂μ = 0)
    {a : Species → ℝ} (ca : Continuous a) (nn : ∀ y, 0 ≤ a y)
    {x : Species} (hx : x ∈ S) (nz : Total.output (velocity k m E R x) ≠ 0) (ax : 0 < a x) :
    0 < ∫ u, a u.val.1 * score k m E R u.val ∂μ := by
  let := isCompact_iff_compactSpace.mp (compact (k := k) (m := m) (E := E) (R := R) h.1.1.compact)
  have mem : x ∈ base μ := by rwa [base_eq q hm h no ann]
  obtain ⟨u,hu,rfl⟩ := mem
  obtain ⟨hf,quad⟩ := score_test (k := k) (m := m) (E := E) (R := R)
  let G := fun v : Pair => a v.1 * score k m E R v
  have gt : AreaTest k m E R G := ⟨(ca.comp continuous_fst).mul hf.1,
    fun x => by simp [G,hf.2.1],fun x v c => by simp only [G,hf.2.2]⟩
  have gq : quadratic G := by
    intro x v c
    unfold G
    rw [quad x v c,mul_left_comm]
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), 0 < a (q.move t u.val.1) :=
    (ca.continuousAt.comp (q.physical hm h.1 u.property.1 0).2.continuousAt).eventually
      (lt_mem_nhds (by simpa [Model.move] using ax))
  obtain ⟨t,lt,at'⟩ := ((detected q hk hm he hr h.1 u.property nz).and_eventually ev).exists
  change 0 < ∫ u, G u.val ∂μ
  rw [← shift q hm h.1 no ann gt gq t]
  let g := fun v : sectionSet k m E R S => G (q.tangentFlow t v.val)
  have c : Continuous g := gt.1.comp ((q.tangentFlow_cont t).comp continuous_subtypeVal)
  have n : 0 ≤ g := fun _ => mul_nonneg (nn _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine lt_of_le_of_ne (integral_nonneg n) ?_
  intro z
  have ae := (integral_eq_zero_iff_of_nonneg n
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp z.symm
  have b : g u = 0 := Measure.support_subset_of_isClosed (isClosed_eq c continuous_const) ae hu
  exact (mul_pos at' lt).ne' b

#print axioms local_positive
end Transverse
end
end GlobalEnvZ.Variation

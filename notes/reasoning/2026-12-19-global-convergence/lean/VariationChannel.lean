import VariationGrowth
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding

open Projection

theorem channel_positive (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (q : Model k E R (region m E R))
    {d : Projection} {μ : Measure (d.normals k m E R S)} [IsProbabilityMeasure μ]
    (ann : ∀ g ∈ d.temporal q h, ∫ x, g x ∂μ = 0)
    (v : Species) (form : d.Form (fun z => (z v)^2))
    (G : Covector Species → ℝ) (a : d.Form G)
    (upward : ∀ (u : Bundle), u.1 ∈ S → sensitive u.2 →
      (∀ t, (q.liftFlow t u).2 v = 0) → G u.2 < G (q.liftFlow 1 u).2) :
    0 < ∫ u, (u.val.2 (v))^2 ∂μ := by
  let := isCompact_iff_compactSpace.mp (d.compact (k := k) (m := m) (E := E) (R := R) h.1.compact)
  refine lt_of_le_of_ne (integral_nonneg (fun _ => sq_nonneg _)) ?_
  intro e
  have tr (t : ℝ) (u) (hu : u ∈ μ.support) : (q.liftFlow t u.val).2 (v) = 0 := by
    have z := (d.shift_form q hk hm he hr h no form t ann).trans e.symm
    let g := fun x : d.normals k m E R S => ((q.liftFlow t x.val).2 (v))^2
    have c : Continuous g := form.1.comp ((q.lift_cont t).comp continuous_subtypeVal).snd
    have ae := (integral_eq_zero_iff_of_nonneg (f := g) (fun _ => sq_nonneg _)
      (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp z
    have b : g u = 0 := Measure.support_subset_of_isClosed (isClosed_eq c continuous_const) ae hu
    exact sq_eq_zero_iff.mp b
  have up (u) (hu : u ∈ μ.support) :
      G u.val.2 < G (q.liftFlow 1 u.val).2 := by
    refine upward _ u.property.1 ?_ (fun t => tr t u hu)
    by_contra bad
    have ez : d.cut u.val.2 = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      exact Classical.byContradiction fun p => bad ⟨d.P v,d.into v,p⟩
    have n := u.property.2.1
    rw [← u.property.2.2.1,ez,norm_zero] at n
    exact zero_ne_one n
  have c : Continuous (fun u : d.normals k m E R S => G u.val.2) :=
    a.1.comp continuous_subtypeVal.snd
  have b : Continuous (fun u : d.normals k m E R S => G (q.liftFlow 1 u.val).2) :=
    a.1.comp ((q.lift_cont 1).comp continuous_subtypeVal).snd
  have strict : ∀ᵐ u ∂μ, G u.val.2 < G (q.liftFlow 1 u.val).2 :=
    by filter_upwards [Measure.support_mem_ae (μ := μ)] with u hu using up u hu
  have ci := c.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have bi := b.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have zz := d.shift_form q hk hm he hr h no a 1 ann
  have eq := (integral_eq_zero_iff_of_nonneg_ae (strict.mono (fun u h => sub_nonneg.mpr h.le))
    (bi.sub ci)).mp (by rw [integral_sub bi ci]; exact sub_eq_zero.mpr zz)
  obtain ⟨u,h1,h2⟩ := (strict.and eq).exists
  exact (sub_pos.mpr h1).ne' h2

#print axioms channel_positive

theorem transfer_positive (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (q : Model k E R (region m E R))
    {d : Projection} {μ : Measure (d.normals k m E R S)} [IsProbabilityMeasure μ]
    (ann : ∀ g ∈ d.temporal q h, ∫ x, g x ∂μ = 0) :
    0 < ∫ u, (u.val.2 (C-U))^2 ∂μ := by
  exact channel_positive hk hm he hr h no q ann (C-U) (transfer_form d) (gauge k)
    (gauge_form d k) (fun _ hu ne tr => (increase hk hm he hr h q hu ne tr).2)

#print axioms transfer_positive
end Binding
end
end GlobalEnvZ.Variation

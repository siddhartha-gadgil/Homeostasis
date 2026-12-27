import VariationAreaSupport
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Transverse
variable (q : Model k E R (region m E R))
theorem base_eq (hm : 0 < m)
    (h : Minimal (invariant k m E R) S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    {μ : Measure (sectionSet k m E R S)} [IsProbabilityMeasure μ]
    (ann : ∀ g ∈ temporal q h.1 no, ∫ x, g x ∂μ = 0) : base μ = S := by
  let := isCompact_iff_compactSpace.mp (compact (k := k) (m := m) (E := E) (R := R) h.1.1.compact)
  have sub : base μ ⊆ S := by
    rintro _ ⟨u,_,rfl⟩
    exact u.property.1
  have ne : (base μ).Nonempty := (Measure.nonempty_support (μ := μ) (by exact NeZero.ne _)).image _
  have cp : IsCompact (base μ) :=
    (Measure.isClosed_support (μ := μ)).isCompact.image continuous_subtypeVal.fst
  apply le_antisymm sub
  apply h.2 _ sub
  refine ⟨⟨cp,fun x hx => h.1.1.totals _ (sub hx),fun x hx => h.1.1.nonneg _ (sub hx),?_⟩,ne⟩
  intro x hx
  have a := q.physical hm h.1 (sub hx)
  refine ⟨fun t => q.move t x,by simp [Model.move],?_,fun t => (a t).2⟩
  intro t
  let w := fun y => infDist y (base μ)
  have cw : Continuous w := continuous_infDist_pt _
  have eq (y) : w y = 0 ↔ y ∈ base μ := (cp.isClosed.mem_iff_infDist_zero ne).symm
  have z : ∫ u, weight k m E R w u.val ∂μ = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ := μ)] with u hu
    exact mul_eq_zero_of_left ((eq _).mpr ⟨u,hu,rfl⟩) _
  obtain ⟨hf,quad⟩ := weight_test (k := k) (m := m) (E := E) (R := R) cw
  have b := (shift q hm h.1 no ann hf quad t).trans z
  let g := fun u : sectionSet k m E R S => weight k m E R w (q.tangentFlow t u.val)
  have c : Continuous g := (weight_test (k := k) (m := m) (E := E) (R := R) cw).1.1.comp ((q.tangentFlow_cont t).comp continuous_subtypeVal)
  have nn : 0 ≤ g := fun _ => mul_nonneg infDist_nonneg (sq_nonneg _)
  have e := (integral_eq_zero_iff_of_nonneg nn
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp b
  have all : μ.support ⊆ {u | g u = 0} :=
    Measure.support_subset_of_isClosed (isClosed_eq c continuous_const) e
  obtain ⟨u,hu,rfl⟩ := hx
  have nz : minor (velocity k m E R (q.move t u.val.1)) (q.push t u.val.1 u.val.2) ≠ 0 := by
    obtain ⟨i,j,ne⟩ := minor_ne (no _ (q.physical hm h.1 u.property.1 t).1)
      (carried q hm h.1 u.property t)
    exact fun e => ne (congrFun (congrFun e i) j)
  exact (eq _).mp ((mul_eq_zero.mp (all hu)).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz)))

#print axioms base_eq
end Transverse
end
end GlobalEnvZ.Variation

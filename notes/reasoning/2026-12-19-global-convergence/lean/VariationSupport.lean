import VariationCarry
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Projection
variable (d : Projection)
variable (q : Model k E R (region m E R))

def base (μ : Measure (d.normals k m E R S)) : Set Species :=
  (fun u => u.val.1) '' μ.support

theorem base_eq (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : Minimal (invariant k m E R) S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    {μ : Measure (d.normals k m E R S)} [IsProbabilityMeasure μ]
    (ann : ∀ g ∈ d.temporal q h.1, ∫ x, g x ∂μ = 0) : d.base μ = S := by
  let := isCompact_iff_compactSpace.mp (d.compact (k := k) (m := m) (E := E) (R := R) h.1.1.compact)
  have sub : d.base μ ⊆ S := by
    rintro _ ⟨u,_,rfl⟩
    exact u.property.1
  have ne : (d.base μ).Nonempty := (Measure.nonempty_support (μ := μ) (by exact NeZero.ne _)).image _
  have cp : IsCompact (d.base μ) :=
    (Measure.isClosed_support (μ := μ)).isCompact.image continuous_subtypeVal.fst
  apply le_antisymm sub
  apply h.2 _ sub
  refine ⟨⟨cp,fun x hx => h.1.1.totals _ (sub hx),fun x hx => h.1.1.nonneg _ (sub hx),?_⟩,ne⟩
  intro x hx
  have a := q.physical hm h.1 (sub hx)
  refine ⟨fun t => q.move t x,by simp [Model.move],?_,fun t => (a t).2⟩
  intro t
  let w := fun y => infDist y (d.base μ)
  have cw : Continuous w := continuous_infDist_pt _
  have eq (y) : w y = 0 ↔ y ∈ d.base μ := (cp.isClosed.mem_iff_infDist_zero ne).symm
  have z : ∫ u, d.weight w u.val ∂μ = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ := μ)] with u hu
    exact mul_eq_zero_of_left ((eq _).mpr ⟨u,hu,rfl⟩) _
  have b := (d.shift q hk hm he hr h.1 no cw t ann).trans z
  let g := fun u : d.normals k m E R S => d.weight w (q.liftFlow t u.val)
  have c : Continuous g := (d.weight_cont cw).comp ((q.lift_cont t).comp continuous_subtypeVal)
  have nn : 0 ≤ g := fun _ => mul_nonneg infDist_nonneg (sq_nonneg _)
  have e := (integral_eq_zero_iff_of_nonneg nn
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp b
  have all : μ.support ⊆ {u | g u = 0} :=
    Measure.support_subset_of_isClosed (isClosed_eq c continuous_const) e
  obtain ⟨u,hu,rfl⟩ := hx
  have sens : sensitive u.val.2 := by
    by_contra bad
    have ez : d.cut u.val.2 = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      exact Classical.byContradiction fun p => bad ⟨d.P v,d.into v,p⟩
    have n := u.property.2.1
    rw [← u.property.2.2.1,ez,norm_zero] at n
    exact zero_ne_one n
  have nz := d.nonzero_pull q hk hm he hr h.1 no u.property.1 t sens
  exact (eq _).mp ((mul_eq_zero.mp (all hu)).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz)))

#print axioms base_eq

end Projection
end
end GlobalEnvZ.Variation

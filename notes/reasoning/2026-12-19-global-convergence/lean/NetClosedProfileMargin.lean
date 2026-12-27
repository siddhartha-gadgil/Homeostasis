import NetClosedProfileExtrema
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace ClosedProfile
open Coupled Coupled.Wide Profile Cube Partition
theorem strict_tube (f : Species → Vec → ℝ)
    (cont : ∀ v, ContinuousAt (fun x : Species × Vec => f x.1 x.2) (sample,v))
    (hom : ∀ p v (b : ℝ), f p (b • v) = b^2*f p v)
    (pos : ∀ v, v ≠ 0 → 0 < f sample v) :
    ∀ᶠ p in 𝓝 sample, ∀ v, v ≠ 0 → 0 < f p v := by
  let S := {x : Species × Vec | 0 < f x.1 x.2}
  have sub : ({sample} : Set Species) ×ˢ Metric.sphere (0:Vec) 1 ⊆ interior S := by
    rintro ⟨p,v⟩ ⟨hp,hv⟩
    change p = sample at hp
    subst p
    have nv : v ≠ 0 := by
      intro e
      change v ∈ Metric.sphere (0:Vec) 1 at hv
      simp [e] at hv
    exact mem_interior_iff_mem_nhds.mpr ((cont v).eventually (lt_mem_nhds (pos v nv)))
  obtain ⟨u,w,hu,_,su,sw,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0:Vec) 1) isOpen_interior sub
  filter_upwards [hu.mem_nhds (su (mem_singleton sample))] with p hp
  intro v e
  have hv : ‖v‖⁻¹ • v ∈ Metric.sphere (0:Vec) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg
      (by positivity : 0 ≤ ‖v‖⁻¹),inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  have a : 0 < f p (‖v‖⁻¹ • v) := interior_subset (h (show (p,‖v‖⁻¹ • v) ∈ u ×ˢ w from
    ⟨hp,sw hv⟩))
  rw [hom] at a
  exact pos_of_mul_pos_right a (sq_nonneg _)


def strict (p : Species) (d i n z o r y : ℝ) :=
  ∀ v : Vec, v ≠ 0 → 0 < Partition.loss p 1 1 d i n z 0 0 o r y v

theorem margin : ∀ᶠ p in 𝓝 sample, strict p 0 0 0 1 1 (amount p) 0 := by
  have a : ∀ᶠ p in 𝓝 sample, ∀ v : Vec, v ≠ 0 →
      0 < Partition.augmented 1 1 0 0 0 1 0 0 1 1 0 0 p v := by
    apply strict_tube _ (Partition.cont _ _ _ _ _ _ _ _ _ _ _ _)
      (Partition.hom _ _ _ _ _ _ _ _ _ _ _ _)
    intro v ne
    unfold Partition.augmented
    rw [Partition.agree,show amount sample = 800 by norm_num [amount,sample],one_mul,zero_mul]
    apply lt_of_lt_of_le _ (RatioCube.gap217 v)
    apply div_pos _ (by norm_num)
    by_contra! e
    apply ne
    ext j
    fin_cases j <;> norm_num <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2),
      sq_nonneg (v 3),sq_nonneg (v 4),sq_nonneg (v 5)]
  filter_upwards [a] with p hp v hv
  simpa only [Partition.augmented,one_mul,zero_mul,add_zero] using hp v hv

#print axioms margin
end ClosedProfile
end
end GlobalEnvZ.Crossing.Net

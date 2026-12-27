import VariationSection
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Transverse

def gradients (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0) :
    Submodule ℝ C(sectionSet k m E R S,ℝ) where
  carrier := {g | ∃ F, AreaTest k m E R F ∧
    ∀ (u : Pair) (hu : u.1 ∈ S) (tr : transversePair k m E R u),
      DifferentiableAt ℝ F u ∧
      fderiv ℝ F u (areaField k m E R u) = ‖strip (velocity k m E R u.1) u.2‖ ^ 2 *
        g ⟨_,member h no hu tr⟩}
  zero_mem' := by
    refine ⟨fun _ => 0,⟨continuous_const,fun _ => rfl,fun _ _ _ => rfl⟩,?_⟩
    intro u _ _
    exact ⟨differentiableAt_const _,by simp⟩
  add_mem' := by
    rintro f g ⟨F,a,b⟩ ⟨G,c,e⟩
    refine ⟨fun u => F u + G u,⟨a.1.add c.1,fun x => by simp only [a.2.1,c.2.1,add_zero],
      fun x v r => by simp only [a.2.2,c.2.2]⟩,?_⟩
    intro u m z
    obtain ⟨df,bf⟩ := b u m z
    obtain ⟨dg,bg⟩ := e u m z
    refine ⟨df.add dg,?_⟩
    rw [fderiv_fun_add df dg]
    change fderiv ℝ F u _ + fderiv ℝ G u _ = _
    rw [bf,bg,add_apply,mul_add]
  smul_mem' := by
    rintro r g ⟨F,a,b⟩
    refine ⟨fun u => r • F u,⟨(continuous_const (y := r)).smul a.1,
      fun x => by simp only [a.2.1,smul_zero],fun x v c => by simp only [a.2.2]⟩,?_⟩
    intro u m z
    obtain ⟨df,bf⟩ := b u m z
    refine ⟨df.const_smul r,?_⟩
    rw [fderiv_fun_const_smul df]
    change r * fderiv ℝ F u _ = _
    rw [bf,smul_apply,smul_eq_mul,mul_left_comm]

theorem common (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (stable : ∀ n > m, Robust.good (k,n,E,R)) :
    ∃ μ : Measure (sectionSet k m E R S), IsProbabilityMeasure μ ∧
      ∀ g ∈ gradients h no, ∫ x, g x ∂μ = 0 := by
  let := isCompact_iff_compactSpace.mp (compact (k := k) (m := m) (E := E) (R := R) h.1.compact)
  apply probability
  rintro g ⟨F,a,b⟩
  obtain ⟨u,hu,tr,e⟩ := area_critical hk hm he hr h no stable a (fun u hu tr => (b u hu tr).1)
  rw [(b u hu tr).2] at e
  exact ⟨_,(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr (nz tr)))⟩

#print axioms common
end Transverse
end
end GlobalEnvZ.Variation

import VariationSphere
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Projection
variable (d : Projection)

def gradients (h : invariant k m E R S) : Submodule ℝ C(d.normals k m E R S,ℝ) where
  carrier := {g | ∃ F, Test F ∧ ∀ (u : Bundle) (hu : u.1 ∈ S) (hz : sensitive u.2)
      (o : u.2 (velocity k m E R u.1) = 0),
      fderiv ℝ F u (coupled k m E R u) = ‖d.cut u.2‖ ^ 2 *
        g ⟨(u.1,d.unit u.2),d.unit_mem h hu hz o⟩}
  zero_mem' := by
    refine ⟨fun _ => 0,⟨continuous_const,fun _ _ => differentiableAt_const _,fun _ _ => rfl⟩,?_⟩
    intros; simp
  add_mem' := by
    rintro f g ⟨F,a,b⟩ ⟨G,c,e⟩
    refine ⟨fun u => F u + G u,⟨a.1.add c.1,fun u z => (a.2.1 u z).add (c.2.1 u z),
      fun u n => by simp only [a.2.2 u n,c.2.2 u n,add_zero]⟩,?_⟩
    intro u m z o
    rw [fderiv_fun_add (a.2.1 u z) (c.2.1 u z)]
    change fderiv ℝ F u _ + fderiv ℝ G u _ = _
    rw [b u m z o,e u m z o,add_apply,mul_add]
  smul_mem' := by
    rintro r g ⟨F,a,b⟩
    refine ⟨fun u => r • F u,⟨(continuous_const (y := r)).smul a.1,fun u z => (a.2.1 u z).const_smul r,
      fun u n => by simp only [a.2.2 u n,smul_zero]⟩,?_⟩
    intro u m z o
    rw [fderiv_fun_const_smul (a.2.1 u z)]
    change r * fderiv ℝ F u _ = _
    rw [b u m z o,smul_apply,smul_eq_mul,mul_left_comm]

theorem common (h : invariant k m E R S)
    (all : ∀ F, Test F → CriticalPoint k m E R S F) :
    ∃ μ : Measure (d.normals k m E R S), IsProbabilityMeasure μ ∧
      ∀ g ∈ d.gradients h, ∫ x, g x ∂μ = 0 := by
  let := isCompact_iff_compactSpace.mp (d.compact (k := k) (m := m) (E := E) (R := R) h.1.compact)
  apply probability
  rintro g ⟨F,a,b⟩
  obtain ⟨u,m,z,o,e⟩ := all F a
  rw [b u m z o] at e
  exact ⟨_,(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr (d.nonzero z)))⟩

#print axioms common

end Projection
end
end GlobalEnvZ.Variation

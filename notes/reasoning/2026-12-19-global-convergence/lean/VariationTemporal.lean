import VariationWindow
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Projection
variable (d : Projection)
variable (q : Model k E R (region m E R))

def temporal (h : invariant k m E R S) : Submodule ℝ C(d.normals k m E R S,ℝ) where
  carrier := {g | ∃ F : Bundle → ℝ, Continuous F ∧
    (∀ u : Bundle, u.1 ∈ S → ¬sensitive u.2 → F u = 0) ∧
    ∀ (u : Bundle) (hu : u.1 ∈ S) (hz : sensitive u.2)
      (o : u.2 (velocity k m E R u.1) = 0),
      HasDerivAt (fun t => F (q.liftFlow t u)) (‖d.cut u.2‖ ^ 2 *
        g ⟨(u.1,d.unit u.2),d.unit_mem h hu hz o⟩) 0}
  zero_mem' := by
    refine ⟨fun _ => 0,continuous_const,fun _ _ _ => rfl,?_⟩
    intros; simpa using hasDerivAt_const (0:ℝ) (0:ℝ)
  add_mem' := by
    rintro f g ⟨F,a,b,r⟩ ⟨G,c,e,s⟩
    refine ⟨fun u => F u + G u,a.add c,fun u m n => by simp [b u m n,e u m n],?_⟩
    intro u m z o
    rw [add_apply,mul_add]
    exact (r u m z o).add (s u m z o)
  smul_mem' := by
    rintro r g ⟨F,a,b,s⟩
    refine ⟨fun u => r * F u,continuous_const.mul a,fun u m n => by simp [b u m n],?_⟩
    intro u m z o
    rw [smul_apply,smul_eq_mul,mul_left_comm]
    exact (s u m z o).const_mul r

theorem extend (hm : 0 < m) (h : invariant k m E R S) : d.gradients h ≤ d.temporal q h := by
  rintro g ⟨F,a,b⟩
  refine ⟨F,a.1,fun u _ => a.2.2 u,?_⟩
  intro u hu z o
  rw [← b u hu z o]
  exact (a.2.1 u z).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (q.lift_deriv hm h hu) (q.lift_zero _).symm

theorem simultaneous (hm : 0 < m) (h : invariant k m E R S)
    {x : ℤ → Species} {z : ℤ → Covector Species} (a : q.Adjoint S x z)
    (nz : sensitive (z 0)) :
    ∃ μ : Measure (d.normals k m E R S), IsProbabilityMeasure μ ∧
      ∀ g ∈ d.temporal q h, ∫ x, g x ∂μ = 0 := by
  let := isCompact_iff_compactSpace.mp (d.compact (k := k) (m := m) (E := E) (R := R) h.1.compact)
  apply probability
  rintro g ⟨F,c,b,r⟩
  obtain ⟨compact,all⟩ := q.compact_hull hm h a
  let u : Bundle := (x 0,z 0)
  obtain ⟨v,hv,maxv⟩ := compact.exists_isMaxOn ⟨u,q.origin u⟩ (c.pow 2).continuousOn
  have atMax (w : Bundle) (hw : w ∈ q.hull u) (ne : sensitive w.2)
      (e : IsLocalExtr (fun t => F (q.liftFlow t w)) 0) : ∃ p, g p = 0 := by
    have a := e.hasDerivAt_eq_zero (r w (all w hw).1 ne (all w hw).2)
    exact ⟨_,(mul_eq_zero.mp a).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr (d.nonzero ne)))⟩
  by_cases zero : F v = 0
  · apply atMax u (q.origin u) nz
    right
    apply Eventually.of_forall
    intro t
    have eq (s) : F (q.liftFlow s u) = 0 := by
      have b : F (q.liftFlow s u) ^ 2 ≤ F v ^ 2 := maxv (q.stays u (q.origin u) s)
      rw [zero] at b
      nlinarith
    exact (eq t).le.trans (eq 0).ge
  have ne : sensitive v.2 := Classical.byContradiction fun nv => zero (b v (all v hv).1 nv)
  have mx : IsLocalMax (fun t => (F (q.liftFlow t v))^2) 0 := by
    apply Eventually.of_forall
    intro t
    change (F (q.liftFlow t v))^2 ≤ (F (q.liftFlow 0 v))^2
    rw [q.lift_zero]
    exact maxv (q.stays u hv t)
  have eq := mx.hasDerivAt_eq_zero ((r v (all v hv).1 ne (all v hv).2).pow 2)
  have p := norm_ne_zero_iff.mpr (d.nonzero ne)
  refine ⟨⟨(v.1,d.unit v.2),d.unit_mem h (all v hv).1 ne (all v hv).2⟩,?_⟩
  simpa [zero,p] using eq

#print axioms simultaneous

end Projection
end
end GlobalEnvZ.Variation

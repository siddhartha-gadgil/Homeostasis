import VariationMoments
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Transverse
variable (q : Model k E R (region m E R))

def temporal (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0) :
    Submodule ℝ C(sectionSet k m E R S,ℝ) where
  carrier := {g | ∃ F : Pair → ℝ, Continuous F ∧ (∀ x, F (x,0) = 0) ∧
    (∀ x ∈ S, ∀ v (c : ℝ), F (x,v - c • velocity k m E R x) = F (x,v)) ∧
    ∀ (u : Pair) (hu : u.1 ∈ S) (tr : transversePair k m E R u),
      HasDerivAt (fun t => F (q.tangentFlow t u))
        (‖strip (velocity k m E R u.1) u.2‖ ^ 2 * g ⟨_,member h no hu tr⟩) 0}
  zero_mem' := by
    refine ⟨fun _ => 0,continuous_const,fun _ => rfl,fun _ _ _ _ => rfl,?_⟩
    intros; simpa using hasDerivAt_const (0:ℝ) (0:ℝ)
  add_mem' := by
    rintro f g ⟨F,a,b,i,r⟩ ⟨G,c,e,j,s⟩
    refine ⟨fun u => F u + G u,a.add c,fun x => by simp [b,e],
      fun x m v t => by simp only [i x m,j x m],?_⟩
    intro u m z
    rw [add_apply,mul_add]
    exact (r u m z).add (s u m z)
  smul_mem' := by
    rintro r g ⟨F,a,b,i,s⟩
    refine ⟨fun u => r * F u,continuous_const.mul a,fun x => by simp [b],
      fun x m v t => by simp only [i x m],?_⟩
    intro u m z
    rw [smul_apply,smul_eq_mul,mul_left_comm]
    exact (s u m z).const_mul r

theorem extend (hm : 0 < m) (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0) :
    gradients h no ≤ temporal q h no := by
  rintro g ⟨F,a,b⟩
  refine ⟨F,a.1,a.2.1,fun x _ => a.2.2 x,?_⟩
  intro u hu tr
  obtain ⟨d,e⟩ := b u hu tr
  rw [← e]
  have r := (q.physical hm h hu 0).2.prodMk (q.push_deriv hm h hu 0 u.2)
  rw [q.push_zero,ContinuousLinearMap.id_apply,show q.move 0 u.1 = u.1 by simp [Model.move]] at r
  change HasDerivAt (fun t => q.tangentFlow t u) (areaField k m E R u) 0 at r
  exact d.hasFDerivAt.comp_hasDerivAt_of_eq 0 r (by simp [Model.tangentFlow,Model.move])

theorem simultaneous (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (stable : ∀ n > m, Robust.good (k,n,E,R)) :
    ∃ μ : Measure (sectionSet k m E R S), IsProbabilityMeasure μ ∧
      ∀ g ∈ temporal q h no, ∫ x, g x ∂μ = 0 := by
  let := isCompact_iff_compactSpace.mp (compact (k := k) (m := m) (E := E) (R := R) h.1.compact)
  obtain ⟨x,v,τ,a⟩ := q.normal hk hm he hr h no stable
  apply probability
  rintro g ⟨F,c,z,i,d⟩
  obtain ⟨u,hu,mass,ne,b⟩ := q.peak_on hk hm he hr h no a (F := F) ⟨c,z,i⟩
  have tr : transversePair k m E R u := ⟨mass,ne⟩
  have p := norm_ne_zero_iff.mpr (nz tr)
  have e : q.tangentFlow 0 u = u := by simp [Model.tangentFlow,Model.move]
  have r := d u hu tr
  refine ⟨⟨_,member h no hu tr⟩,?_⟩
  by_cases zero : F u = 0
  · have w : (fun t => F (q.tangentFlow t u)) = fun _ => (0:ℝ) := by
      funext t
      have j := b t
      rw [zero] at j
      nlinarith
    rw [w] at r
    exact (mul_eq_zero.mp (r.unique (hasDerivAt_const _ _))).resolve_left (pow_ne_zero _ p)
  have mx : IsLocalMax (fun t => F (q.tangentFlow t u)^2) 0 := by
    apply Eventually.of_forall
    intro t
    change F (q.tangentFlow t u)^2 ≤ F (q.tangentFlow 0 u)^2
    rw [e]; exact b t
  simpa [zero,p,e] using mx.hasDerivAt_eq_zero (r.pow 2)

#print axioms simultaneous
end Transverse
end
end GlobalEnvZ.Variation

import VariationLift
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

def Test (F : Bundle → ℝ) : Prop :=
  Continuous F ∧ (∀ u, sensitive u.2 → DifferentiableAt ℝ F u) ∧
  ∀ u, ¬sensitive u.2 → F u = 0

def CriticalPoint (k : Nine.Rates) (m E R : ℝ) (S : Set Species) (F : Bundle → ℝ) : Prop :=
  ∃ u : Bundle, u.1 ∈ S ∧ sensitive u.2 ∧ u.2 (velocity k m E R u.1) = 0 ∧
    fderiv ℝ F u (coupled k m E R u) = 0

namespace Model
variable (q : Model k E R (region m E R))

theorem stationary (hm : 0 < m) (h : invariant k m E R S)
    {x : ℤ → Species} {z : ℤ → Covector Species} (a : q.Adjoint S x z)
    (nz : sensitive (z 0)) {F : Bundle → ℝ} (hf : Test F) :
    CriticalPoint k m E R S F := by
  obtain ⟨compact,all⟩ := q.compact_hull hm h a
  let u : Bundle := (x 0,z 0)
  have d (v : Bundle) (hv : v ∈ q.hull u) (ne : sensitive v.2) :
      HasDerivAt (fun t => F (q.liftFlow t v)) (fderiv ℝ F v (coupled k m E R v)) 0 :=
    (hf.2.1 v ne).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (q.lift_deriv hm h (all _ hv).1) (q.lift_zero _).symm
  obtain ⟨v,hv,maxv⟩ := compact.exists_isMaxOn ⟨u,q.origin u⟩
    (hf.1.pow 2).continuousOn
  by_cases zero : F v = 0
  · refine ⟨u,(all _ (q.origin u)).1,nz,(all _ (q.origin u)).2,?_⟩
    have e : (fun t => F (q.liftFlow t u)) = fun _ => (0:ℝ) := by
      funext t
      have b : F (q.liftFlow t u) ^ 2 ≤ F v ^ 2 := maxv (q.stays u (q.origin u) t)
      rw [zero] at b
      nlinarith
    have r := d u (q.origin u) nz
    rw [e] at r
    exact r.unique (hasDerivAt_const _ _)
  have ne : sensitive v.2 := Classical.byContradiction fun nv => zero (hf.2.2 v nv)
  refine ⟨v,(all v hv).1,ne,(all v hv).2,?_⟩
  have mx : IsLocalMax (fun t => (F (q.liftFlow t v))^2) 0 := by
    apply Eventually.of_forall
    intro t
    change (F (q.liftFlow t v))^2 ≤ (F (q.liftFlow 0 v))^2
    rw [q.lift_zero]
    exact maxv (q.stays u hv t)
  have r := mx.hasDerivAt_eq_zero ((d v hv ne).pow 2)
  simpa [zero] using r

#print axioms stationary

end Model
end
end GlobalEnvZ.Variation

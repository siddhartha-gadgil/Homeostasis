import VariationBack
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

theorem preserve (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    {x v : Species} (hx : x ∈ S) (hv : envzCons v = 0) (t : ℝ) :
    envzCons (q.push t x v) = 0 := by
  rcases le_total 0 t with ht | ht
  · exact (q.move_totals_at hk he hr (in_initial hk hm he hr h.1 no _ hx) v ht).trans
      (by rw [hv,smul_zero])
  have mem := (q.physical hm h hx t).1
  have a := q.move_totals_at hk he hr (in_initial hk hm he hr h.1 no _ mem)
    (q.push t x v) (neg_nonneg.mpr ht)
  have e : q.push (-t) (q.move t x) (q.push t x v) = v :=
    DFunLike.congr_fun (Flow.fderiv_neg_comp (ϕ := q.clock) (t := t) (x := x)
      (q.move_diff _ _) (q.move_diff _ _)) v
  exact (smul_eq_zero.mp (a.symm.trans ((congrArg envzCons e).trans hv))).resolve_left
    (Real.exp_pos _).ne'
end Model

def WholeAdjoint (k : Nine.Rates) (m E R : ℝ) (S : Set Species)
    (y : ℝ → Species) (z : ℝ → Covector Species) : Prop :=
  (∃ B, ∀ t, ‖z t‖ ≤ B) ∧
  ∀ t, y t ∈ S ∧ HasDerivAt y (velocity k m E R (y t)) t ∧
    HasDerivAt z (-(z t).comp (fderiv ℝ (velocity k m E R) (y t))) t ∧
    z t (velocity k m E R (y t)) = 0 ∧
    ∃ v, envzCons v = 0 ∧ z t v ≠ 0

namespace Model
variable (q : Model k E R (region m E R))
theorem whole (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    {x : ℤ → Species} {z : ℤ → Covector Species} (a : q.Adjoint S x z) :
    WholeAdjoint k m E R S (fun t => q.move t (x 0)) (q.pull (x 0) (z 0)) := by
  obtain ⟨v,hv,ne⟩ := q.restriction hk hm he hr h no a
  obtain ⟨hx,_,_,ortho,_⟩ := a.2 0
  have p := q.physical hm h hx
  refine ⟨q.pull_bound h.1.compact a (fun t => (p t).1),fun t =>
    ⟨(p t).1,(p t).2,q.pull_deriv hm h hx _ t,q.pull_orthogonal hm h hx ortho t,
      q.push t (x 0) v,q.preserve hk hm he hr h no hx hv t,?_⟩⟩
  rwa [q.pairing_const]

#print axioms whole

end Model
end
end GlobalEnvZ.Variation

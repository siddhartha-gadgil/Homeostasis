import VariationForward
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

theorem pull_deriv (hm : 0 < m) (h : invariant k m E R S) {x : Species} (hx : x ∈ S)
    (z : Covector Species) (t : ℝ) :
    HasDerivAt (q.pull x z)
      (-(q.pull x z t).comp (fderiv ℝ (velocity k m E R) (q.move t x))) t := by
  have d := ((q.pull_regular x z).differentiable (by norm_num) t).hasDerivAt
  convert d using 1
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨v,hv⟩ := q.move_onto t x u
  change q.push t x v = u at hv
  rw [← hv]
  have a := d.clm_apply (q.push_deriv hm h hx t v)
  have e : (fun s => q.pull x z s (q.push s x v)) = fun _ => z v :=
    funext (q.pairing_const x v z)
  rw [e] at a
  have r := a.unique (hasDerivAt_const t (z v))
  exact (eq_neg_of_add_eq_zero_left r).symm

theorem pull_orthogonal (hm : 0 < m) (h : invariant k m E R S) {x : Species} (hx : x ∈ S)
    {z : Covector Species} (hz : z (velocity k m E R x) = 0) (t : ℝ) :
    q.pull x z t (velocity k m E R (q.move t x)) = 0 := by
  have d {y : Species} (hy : y ∈ S) :
      HasDerivAt (fun s => q.clock s y) (velocity k m E R y) 0 := by
    have a := (q.physical hm h hy 0).2
    rw [show q.move 0 y = y by simp [move]] at a
    exact a
  have e := Flow.fderiv_apply_of_hasDerivAt (ϕ := q.clock) (t := t) (x := x)
    (d hx) (d (q.physical hm h hx t).1) (q.move_diff _ _)
  exact (congrArg (q.pull x z t) e.symm).trans ((q.pairing_const _ _ _ _).trans hz)

#print axioms pull_deriv
#print axioms pull_orthogonal

end Model
end
end GlobalEnvZ.Variation

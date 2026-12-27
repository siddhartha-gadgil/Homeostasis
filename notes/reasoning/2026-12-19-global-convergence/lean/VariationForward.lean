import VariationSamples
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

theorem augment (x v : Species) (t : ℝ) :
    q.tangent (m,x) (0,v) t = (0,q.push t x v) := by
  have f : DifferentiableAt ℝ (q.flow t) (m,x) :=
    (q.regular.differentiable (by norm_num) (t,m,x)).comp (m,x)
      ((hasFDerivAt_const t (m,x)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (m,x))).differentiableAt
  have e : (fun w : Space => (q.flow t w).1) = Prod.fst := funext fun w => q.growth w t
  have a := f.hasFDerivAt.fst
  rw [e] at a
  have d := a.unique (ContinuousLinearMap.fst ℝ ℝ Species).hasFDerivAt
  exact Prod.ext (DFunLike.congr_fun d (0,v)) (q.move_deriv t x v).symm

theorem jacobian (k : Nine.Rates) (m E R : ℝ) (x v : Species) :
    (fderiv ℝ (extended k E R) (m,x) (0,v)).2 =
      fderiv ℝ (velocity k m E R) x v := by
  have h := ((smooth k E R).differentiable (by norm_num) (m,x)).hasFDerivAt
  have a := h.comp x ((hasFDerivAt_const m x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  have d : DifferentiableAt ℝ (velocity k m E R) x := a.snd.differentiableAt
  exact DFunLike.congr_fun (a.snd.unique d.hasFDerivAt) v

theorem push_deriv (hm : 0 < m) (h : invariant k m E R S) {x : Species} (hx : x ∈ S)
    (t : ℝ) (v : Species) :
    HasDerivAt (fun s => q.push s x v)
      (fderiv ℝ (velocity k m E R) (q.move t x) (q.push t x v)) t := by
  let y := fun s => q.move s x
  have mem (s) : (m,y s) ∈ region m E R := by
    have a := (q.physical hm h hx s).1
    have b := species_bound E R _ (h.1.totals _ a) (h.1.nonneg _ a)
    exact ⟨⟨hm.le,(lt_add_one _).le⟩,b.1,fun i => (b.2 i).trans (by linarith)⟩
  have d := q.linearized mem (fun s => (q.physical hm h hx s).2) (0,v) t
  rw [show y 0 = x by simp [y,move]] at d
  have a := (ContinuousLinearMap.snd ℝ ℝ Species).hasFDerivAt.comp_hasDerivAt t d
  have e : (ContinuousLinearMap.snd ℝ ℝ Species) ∘ q.tangent (m,x) (0,v) =
      (fun s => q.push s x v) := by
    funext s
    exact (q.move_deriv s x v).symm
  rw [e,q.augment] at a
  rw [← jacobian]
  exact a

#print axioms push_deriv

end Model
end
end GlobalEnvZ.Variation

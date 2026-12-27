import VariationCochain
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

theorem carry (x : Space) :
    q.tangent x (q.field x) 1 = q.field (q.flow 1 x) := by
  have t : DifferentiableAt ℝ (q.flow 1) x :=
    (q.regular.differentiable (by norm_num) (1,x)).comp x
      ((hasFDerivAt_const (1:ℝ) x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)).differentiableAt
  have d (s : ℝ) : HasDerivAt (fun a => q.flow a x) (q.field (q.flow s x)) s :=
    hasDerivAt_flowOfLipschitz q.lip x s
  have a := t.hasFDerivAt.comp_hasDerivAt_of_eq 0 (d 0) (by simp)
  have b := (d 1).scomp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add 1) (by simp)
  have eq : q.flow 1 ∘ (fun a => q.flow a x) =
      (fun a => q.flow a x) ∘ (fun a : ℝ => 1 + id a) := by
    funext s
    exact (q.flow.map_add 1 s x).symm
  rw [eq] at a
  simpa [tangent] using a.unique b

theorem transport {x y : Species} (eq : y = (q.flow 1 (m,x)).2)
    (a : (m,x) ∈ region m E R) (b : (m,y) ∈ region m E R) :
    (q.tangent (m,x) (0,velocity k m E R x) 1).2 = velocity k m E R y := by
  have e := q.carry (m,x)
  rw [show q.flow 1 (m,x) = (m,y) from Prod.ext (q.growth _ _) eq.symm,
    (q.agrees _ a).eq_of_nhds,(q.agrees _ b).eq_of_nhds] at e
  exact congrArg Prod.snd e

theorem time_zero {x y : Species} (eq : y = (q.flow 1 (m,x)).2)
    (b : (m,y) ∈ region m E R) {u v : Dual}
    (rel : ∀ w, v (q.row x w 0) + u (nextBlock w) = 0) :
    v (0,velocity k m E R y) = 0 := by
  have t := rel ((1:ℝ),(0:Species))
  have step : q.step x (1,0) = velocity k m E R y := by
    rw [q.step_eq eq b]
    simp [tangent,show ((0:ℝ),(0:Species)) = (0:Space) from rfl]
  change v (q.row x (1,0) 0) + u 0 = 0 at t
  rw [map_zero,add_zero] at t
  have e : q.row x (1,0) 0 = -((0:ℝ),velocity k m E R y) := by
    simp [row,step,Prod.neg_mk]
  rwa [e,map_neg,neg_eq_zero] at t

theorem phase_zero {x y : Species} (eq : y = (q.flow 1 (m,x)).2)
    (a : (m,x) ∈ region m E R) (b : (m,y) ∈ region m E R) (ne : velocity k m E R x ≠ 0)
    {u v : Dual} (rel : ∀ w, v (q.row x w 0) + u (nextBlock w) = 0)
    (hu : u (0,velocity k m E R x) = 0) :
    v (1,0) = 0 := by
  let f := velocity k m E R x
  let c := ∑ j, f j * f j
  have pos : 0 < c := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
  have t := rel ((0:ℝ),f)
  have step : q.step x (0,f) = velocity k m E R y := by
    rw [q.step_eq eq b]
    simp only [zero_smul,add_zero]
    exact q.transport eq a b
  have e : q.row x (0,f) 0 = c • ((1:ℝ),(0:Species)) - ((0:ℝ),velocity k m E R y) := by
    unfold row
    rw [step]
    simp [Prod.smul_mk,Prod.mk_sub_mk,c,f]
  change v (q.row x (0,f) 0) + u (0,velocity k m E R x) = 0 at t
  rw [hu,add_zero,e,map_sub,q.time_zero eq b rel,sub_zero,map_smul,smul_eq_mul] at t
  exact (mul_eq_zero.mp t).resolve_left pos.ne'

theorem dual_eq {x y : Species} (eq : y = (q.flow 1 (m,x)).2)
    (b : (m,y) ∈ region m E R) {u v : Dual}
    (rel : ∀ w, v (q.row x w 0) + u (nextBlock w) = 0)
    (hv : v (1,0) = 0) (s : Species) :
    u (0,s) = v (0,(q.tangent (m,x) (0,s) 1).2) := by
  let c := ∑ j, velocity k m E R x j * s j
  have e : q.row x (0,s) 0 = c • ((1:ℝ),(0:Species)) - ((0:ℝ),(q.tangent (m,x) (0,s) 1).2) := by
    unfold row
    rw [q.step_eq eq b]
    simp [Prod.smul_mk,Prod.mk_sub_mk,c]
  have t := rel ((0:ℝ),s)
  change v (q.row x (0,s) 0) + u (0,s) = 0 at t
  rw [e,map_sub,map_smul,hv,smul_zero,zero_sub,neg_add_eq_zero] at t
  exact t.symm

end Model
end
end GlobalEnvZ.Variation

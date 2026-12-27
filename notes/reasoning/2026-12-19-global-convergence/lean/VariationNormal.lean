import VariationChain
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

theorem time_step (x : Species) :
    fderiv ℝ q.response (1,m,x) (1,0,0) = (q.field (q.flow 1 (m,x))).2 := by
  have d := ((show ContDiff ℝ 2 q.response from q.regular.snd).differentiable
    (by norm_num) (1,m,x)).hasFDerivAt
  have a := d.comp_hasDerivAt_of_eq 1 ((hasDerivAt_id (1:ℝ)).prodMk
    (hasDerivAt_const (1:ℝ) (m,x))) rfl
  have b := (ContinuousLinearMap.snd ℝ ℝ Species).hasFDerivAt.comp_hasDerivAt (1:ℝ)
    (hasDerivAt_flowOfLipschitz q.lip (m,x) 1)
  exact a.unique b

theorem state_step (x v : Species) :
    fderiv ℝ q.response (1,m,x) (0,0,v) = (q.tangent (m,x) (0,v) 1).2 := by
  have d := ((show ContDiff ℝ 2 q.response from q.regular.snd).differentiable
    (by norm_num) (1,m,x)).hasFDerivAt
  have a := d.comp (m,x) ((hasFDerivAt_const (1:ℝ) (m,x)).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) (m,x)))
  have t : DifferentiableAt ℝ (q.flow 1) (m,x) :=
    (q.regular.differentiable (by norm_num) (1,m,x)).comp (m,x)
      ((hasFDerivAt_const (1:ℝ) (m,x)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (m,x))).differentiableAt
  have eq := a.unique t.hasFDerivAt.snd
  exact DFunLike.congr_fun eq (0,v)

theorem step_eq {x y : Species} (hy : y = (q.flow 1 (m,x)).2)
    (mem : (m,y) ∈ region m E R) (w : Space) :
    q.step x w = (q.tangent (m,x) (0,w.2) 1).2 + w.1 • velocity k m E R y := by
  have e : (w.1,(0:ℝ),w.2) = ((0:ℝ),(0:ℝ),w.2) + w.1 • ((1:ℝ),(0:ℝ),(0:Species)) := by
    simp [Prod.smul_mk,Prod.mk_add_mk]
  have f : q.flow 1 (m,x) = (m,y) := Prod.ext (q.growth _ _) hy.symm
  unfold step
  rw [e,map_add,map_smul,q.time_step,q.state_step,f,(q.agrees _ mem).eq_of_nhds]
  rfl

def NormalChain (S : Set Species) (x v : ℤ → Species) (τ : ℤ → ℝ) : Prop :=
  (∃ i, v i ≠ 0) ∧ ∀ i, x i ∈ S ∧ ‖v i‖ ≤ 1 ∧ |τ i| ≤ 1 ∧
    x (i+1) = (q.flow 1 (m,x i)).2 ∧
    (∑ j, velocity k m E R (x i) j * v i j) = 0 ∧
    v (i+1) = (q.tangent (m,x i) (0,v i) 1).2 + τ i • velocity k m E R (x (i+1))

theorem normal (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (stable : ∀ n > m, Robust.good (k,n,E,R)) :
    ∃ x v τ, q.NormalChain S x v τ := by
  obtain ⟨x,w,one,all⟩ := q.bounded_chain hk hm he hr h no stable
  have recu (i : ℤ) : (w (i+1)).2 = (q.tangent (m,x i) (0,(w i).2) 1).2 +
      (w i).1 • velocity k m E R (x (i+1)) := by
    obtain ⟨_,_,eq,_,step⟩ := all i
    rw [step,q.step_eq eq]
    have a := (all (i+1)).1
    have b := species_bound E R _ (h.1.totals _ a) (h.1.nonneg _ a)
    exact ⟨⟨hm.le,(lt_add_one _).le⟩,b.1,fun j => (b.2 j).trans (by linarith)⟩
  refine ⟨x,fun i => (w i).2,fun i => (w i).1,?_,?_⟩
  · by_contra! z
    have e := recu 0
    rw [z,z] at e
    have zero : (w 0).1 = 0 := by
      have a : (w 0).1 • velocity k m E R (x (0+1)) = 0 := by
        simpa [tangent,show ((0:ℝ),(0:Species)) = (0:Space) from rfl] using e.symm
      exact (smul_eq_zero.mp a).resolve_right (no _ (all _).1)
    have : w 0 = 0 := Prod.ext zero (z 0)
    simp [this] at one
  intro i
  obtain ⟨mem,bd,eq,phase,_⟩ := all i
  exact ⟨mem,(norm_snd_le _).trans bd,(norm_fst_le _).trans bd,eq,phase,recu i⟩

#print axioms normal

end Model
end
end GlobalEnvZ.Variation

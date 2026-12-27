import VariationAllTime
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R))

theorem push_velocity (hm : 0 < m) (h : invariant k m E R S) {x : Species} (hx : x ∈ S)
    (t : ℝ) : q.push t x (velocity k m E R x) = velocity k m E R (q.move t x) := by
  have d {y : Species} (hy : y ∈ S) :
      HasDerivAt (fun s => q.clock s y) (velocity k m E R y) 0 := by
    have a := (q.physical hm h hy 0).2
    rw [show q.move 0 y = y by simp [move]] at a
    exact a
  exact Flow.fderiv_apply_of_hasDerivAt (ϕ := q.clock) (t := t) (x := x)
    (d hx) (d (q.physical hm h hx t).1) (q.move_diff _ _)

theorem phase_samples (hm : 0 < m) (h : invariant k m E R S)
    {x v : ℤ → Species} {τ : ℤ → ℝ} (a : q.NormalChain S x v τ) (i : ℤ) :
    q.move i (x 0) = x i ∧
    ∃ c : ℝ, q.push i (x 0) (v 0) = v i + c • velocity k m E R (x i) := by
  have step (j : ℤ) : q.move 1 (x j) = x (j+1) ∧
      q.push 1 (x j) (v j) = v (j+1) - τ j • velocity k m E R (x (j+1)) := by
    obtain ⟨_,_,_,eq,_,rel⟩ := a.2 j
    rw [q.augment] at rel
    exact ⟨eq.symm,eq_sub_iff_add_eq.mpr rel.symm⟩
  induction i using Int.induction_on with
  | zero => exact ⟨by simp [move],0,by simp⟩
  | succ i ih =>
    obtain ⟨e,c,f⟩ := ih
    rw [Int.cast_add,Int.cast_one,add_comm (↑(i:ℤ) : ℝ),q.move_add,q.push_add,e]
    refine ⟨(step _).1,c-τ i,?_⟩
    rw [ContinuousLinearMap.comp_apply,f,map_add,map_smul,q.push_velocity hm h (a.2 _).1,
      (step _).1,(step _).2,sub_smul]
    abel
  | pred i ih =>
    obtain ⟨e,c,f⟩ := ih
    obtain ⟨mx,mv⟩ := step (-(i:ℤ)-1)
    rw [sub_add_cancel] at mx mv
    have ex : q.move (-1) (x (-i)) = x (-↑i-1) := by
      rw [← mx,← q.move_add,neg_add_cancel]
      simp [move]
    rw [Int.cast_sub,Int.cast_one,sub_eq_add_neg,add_comm (↑(-(i:ℤ)) : ℝ),q.move_add,q.push_add,e]
    refine ⟨ex,c+τ (-↑i-1),?_⟩
    have back := congrArg (q.push (-1) (x (-i))) mv
    rw [map_sub,map_smul,q.push_velocity hm h (a.2 _).1,ex] at back
    rw [← mx,← ContinuousLinearMap.comp_apply,← q.push_add,neg_add_cancel,q.push_zero,
      ContinuousLinearMap.id_apply,mx] at back
    rw [ContinuousLinearMap.comp_apply,f,map_add,map_smul,q.push_velocity hm h (a.2 _).1,ex,
      add_smul,back]
    abel

#print axioms phase_samples
end Model
end
end GlobalEnvZ.Variation

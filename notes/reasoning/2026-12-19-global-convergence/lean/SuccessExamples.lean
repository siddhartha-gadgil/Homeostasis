import SuccessOrder

namespace GlobalEnvZ.Success
open Nine
noncomputable section

/-- Two parameter paths into the physical inequalities. The transfer success
probability can approach one even with the autophosphorylation rate fixed. -/
theorem example_order {F D I : ℝ} (hf : 0 < F) (hf' : F ≤ 1)
    (hd : 5 ≤ D) (hi : 2*F ≤ I*D) :
    Order 2 10 1 D F I (1/2) 2 1 := by
  have hp : 0 < D := by linarith
  refine ⟨one_pos,hf,by norm_num,by norm_num,by norm_num,by norm_num; linarith,
    by norm_num,hf',by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩
  · unfold cap
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ hp]; linarith

theorem near_certain {ε : ℝ} (hε : 0 < ε) :
    ∃ I D : ℝ, 0 < I ∧ 1-ε < (1/2)/(I+1/2) ∧ (1/2)/(I+1/2) < 1 ∧
      Order 2 10 1 D 1 I (1/2) 2 1 ∧ Order 2 10 1 5 I I (1/2) 2 1 := by
  let I := min 1 (ε/4)
  have hi : 0 < I := lt_min one_pos (by positivity)
  have hu : I ≤ ε/4 := min_le_right _ _
  refine ⟨I,5+2/I,hi,?_,?_,?_,?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith [mul_pos hε hi]
  · rw [div_lt_one (by positivity)]; linarith
  · apply example_order one_pos le_rfl (by linarith [show 0 < 2/I by positivity])
    linarith [mul_div_cancel₀ (2:ℝ) hi.ne']
  · exact example_order hi (min_le_left _ _) le_rfl (by linarith)

#print axioms near_certain
end
end GlobalEnvZ.Success

import NucleotideExamples

namespace GlobalEnvZ.Nucleotide
noncomputable section

variable {G I b l E R m : ℝ}

/-- AM-GM gives an obstruction to this particular certificate. -/
theorem gain_bound {J q : ℝ} (hj : 0 < J) (hg : 0 ≤ G) (hq : 0 < q) :
    (q-1)*(G/q-J) ≤ (Real.sqrt G-Real.sqrt J)^2 := by
  apply le_of_mul_le_mul_left _ hq
  have h := sq_nonneg (Real.sqrt G-q*Real.sqrt J)
  linarith only [h,congrArg (fun x => (1-q)*x) (Real.sq_sqrt hg),
    congrArg (fun x => (q^2-q)*x) (Real.sq_sqrt hj.le),
    congrArg (fun x => (q-1)*x) (mul_div_cancel₀ G hq.ne')]

/-- Exact upper boundary in the example, with no lower bound on dissociation. -/
theorem rapid (hi : 0 < I)
    (hg : (Real.sqrt (1/2)+Real.sqrt (2/11))^2 ≤ G) :
    Works (sample b I l) G (1+2/Real.sqrt 11) := by
  let s := 2/Real.sqrt 11
  have hs : 0 < s := by unfold s; positivity
  have h2 : s^2 = 4/11 := by
    unfold s
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have ub : s ≤ 1 := by nlinarith
  have lb : 1/2 ≤ s := by nlinarith
  have root : Real.sqrt (1/2)*s = Real.sqrt (2/11) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,h2,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
  have le : (1+s)^2*(1/2) ≤ G := by
    rw [← root,← mul_one_add, mul_pow,Real.sq_sqrt (by norm_num)] at hg
    linarith
  have pl : 0 < 1+s := by positivity
  have div : (1+s)*(1/2) ≤ G/(1+s) :=
    (le_div_iff₀ pl).mpr (by linarith)
  change Capture 1 5 1 I (1/2) 1 G (1+s)
  refine ⟨by linarith,by linarith,?_,?_⟩
  · unfold f
    linarith only [hi,h2,mul_le_mul_of_nonneg_left div hs.le]
  · norm_num [δ]
    apply add_nonneg
    · exact mul_nonneg (by linarith) hi.le
    · exact mul_nonneg (by linarith) (by linarith)

#print axioms gain_bound
#print axioms rapid
end
end GlobalEnvZ.Nucleotide

import NineLift

namespace GlobalEnvZ.Nine
noncomputable section

namespace Shape
variable (p : Shape)

theorem corrected {a z t w c q j b : ℝ} (ht : Trap p.d w a z t c)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : w+|q|+|j| ≤ 1) :
    vec a (z+q) t (-w) (w+j) (c+j*b) ∈ p.ball := by
  let x := vec a z t (-w) w c
  let y := vec 0 1 0 0 0 0
  let u := vec 0 0 0 0 1 b
  have hy : p.costOf y ≤ 1 := by
    apply gauge_le_one_of_mem
    apply p.atom
    exact Or.inl ⟨by unfold base; simp [y,vec]; constructor <;> norm_num; exact zero_le_one.trans (p.low.trans p.high),by simp [W,y,vec]⟩
  have hu : p.costOf u ≤ 1 := by
    apply gauge_le_one_of_mem
    apply p.atom
    exact Or.inl ⟨by unfold base; simp [u,vec]; constructor <;> norm_num <;> assumption,
      by simp [W,u,vec]⟩
  have he : vec a (z+q) t (-w) (w+j) (c+j*b) = x + q • y + j • u := by
    ext i
    fin_cases i <;> simp [x,y,u,vec]
  rw [he]
  apply p.member
  refine (p.add _ _).trans (le_trans ?_ hc)
  exact add_le_add ((p.add x _).trans (add_le_add (p.cost_trap ht)
    (by rw [p.scale]; exact mul_le_of_le_one_right (abs_nonneg _) hy)))
    (by rw [p.scale]; exact mul_le_of_le_one_right (abs_nonneg _) hu)

end Shape

variable {A B C D F U J K O d g s L a z t c e : ℝ}

theorem Test.corner_step (h : Test A B C D F U J K O d g s) (p : Shape) (hp : p.d = d)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) (hf : 0 ≤ F)
    (hj : 0 ≤ J) (hk : O ≤ K) (hl : 0 ≤ L) (hl' : L ≤ cap A B C D F K O)
    (x : Trap d 1 a z t c) (he : 0 ≤ e)
    (h₁ : e*(A+B+L) ≤ 1) (h₂ : e*(B+C) ≤ 1)
    (h₃ : e*(C+d*L+D+F) ≤ 1) (h₄ : e*(U+J+K+L) ≤ 1) :
    vec (a+e*(B*z-(A+L)*a-K)) (z+e*(A*a+D*t+J*c-(B+C)*z))
      (t+e*(C*z-(D+F)*t)) (-1+e*(L*a+K)) (1+e*(-O-J*c)) (c-e*((U+J)*c)) ∈ p.ball := by
  obtain ⟨hcorr,ht⟩ := h.trap ha hb hc hd hf hj hk hl hl' x he h₁ h₂ h₃ h₄
  rw [← hp] at ht
  have hm := p.corrected (q := e*(J*c-F*t)) (j := e*(K-O+L*a-J*c)) ht x.c0 x.c1 (by
    rw [abs_mul,abs_mul,abs_of_nonneg he]
    linarith only [mul_le_mul_of_nonneg_left hcorr he])
  convert hm using 1
  congr 1 <;> ring

#print axioms Test.corner_step
end
end GlobalEnvZ.Nine

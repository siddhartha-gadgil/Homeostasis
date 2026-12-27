import SuccessMix

namespace GlobalEnvZ.Success
open Nine
noncomputable section
namespace Shape
variable (p : Shape)

theorem pure_bound {b : ℝ} (hb : 0 ≤ b) : p.costOf (vec 0 0 0 0 0 b) ≤ b := by
  have eq : vec 0 0 0 0 0 b = b • pureC := by
    ext i; fin_cases i <;> simp [vec,pureC]
  rw [eq,p.scale,abs_of_nonneg hb]
  exact mul_le_of_le_one_right hb p.pure_cost

theorem w_bound {w c : ℝ} (hw : 0 ≤ w) (hc : 0 ≤ c) (hc' : c ≤ w) :
    p.costOf (vec 0 0 0 0 w c) ≤ w := by
  have h : Cone p.δ p.g p.s 0 0 0 0 w c :=
    ⟨le_rfl,by simp,by simp,le_rfl,hw,by simpa,hc'⟩
  simpa using p.cost_base h

theorem z_bound {z c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ z) :
    p.costOf (vec 0 (-z) 0 0 0 c) ≤ z := by
  have h : Cone p.δ p.g p.s 0 z 0 0 0 (-c) :=
    ⟨le_rfl,by simpa using hc.trans hc',by simp,le_rfl,le_rfl,
      by linarith [mul_nonneg p.delta.le (hc.trans hc')],by linarith⟩
  rw [← p.neg,show -vec 0 (-z) 0 0 0 c = vec 0 z 0 0 0 (-c) by
    ext i; fin_cases i <;> simp [vec]]
  simpa using p.cost_base h

theorem corrected {a z t w c q j b r : ℝ} (ht : Trap p.d w a z t c)
    (hb : 0 ≤ b) (hb' : b ≤ j) (hr : 0 ≤ r) (hc : w+|q|+j+r ≤ 1) :
    vec a (z+q) t (-w) (w+j) (c+b+r) ∈ p.ball := by
  let x := vec a z t (-w) w c
  let y := vec 0 (-1) 0 0 0 0
  let u := vec 0 0 0 0 j b
  let v := vec 0 0 0 0 0 r
  have hy : p.costOf y ≤ 1 := p.z_bound le_rfl zero_le_one
  have he : vec a (z+q) t (-w) (w+j) (c+b+r) = x + (-q) • y + u + v := by
    ext i; fin_cases i <;> simp [x,y,u,v,vec]
  rw [he]
  apply p.member
  refine (p.add _ _).trans (le_trans ?_ hc)
  exact add_le_add ((p.add _ _).trans (add_le_add
    ((p.add x _).trans (add_le_add (p.cost_trap ht)
      (by rw [p.scale,abs_neg]; exact mul_le_of_le_one_right (abs_nonneg _) hy)))
    (p.w_bound (hb.trans hb') hb hb'))) (p.pure_bound hr)

theorem pure_step {e U J : ℝ} (hj : 0 < J) (he : 0 ≤ e)
    (hr : p.ρ = 1+U/J) (h : e*(U+J) ≤ 1) :
    vec 0 (e*J) 0 0 (-(e*J)) (1-e*(U+J)) ∈ p.ball := by
  let x := vec 0 0 0 0 0 (1-e*(U+J))
  let y := vec (-0) (-1) (-0) 0 1 0
  have hy : p.costOf y ≤ p.ρ :=
    p.extra_cost (.single ⟨le_rfl,zero_le_one,le_rfl,by norm_num⟩ le_rfl zero_le_one)
  have eq : vec 0 (e*J) 0 0 (-(e*J)) (1-e*(U+J)) = x + (-(e*J)) • y := by
    ext i; fin_cases i <;> simp [x,y,vec]
  rw [eq]
  apply p.member
  apply (p.add _ _).trans
  have hp := mul_nonneg he hj.le
  rw [p.scale,abs_neg,abs_of_nonneg hp]
  apply (add_le_add (p.pure_bound (sub_nonneg.mpr h)) (mul_le_mul_of_nonneg_left hy hp)).trans
  rw [hr]
  field_simp
  linarith

end Shape

variable {A B C D F U J K O d g s δ L a z t c e : ℝ}
theorem Test.corner_step (h : Test A B C D F U J K O d g s δ) (p : Shape) (hp : p.d = d)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) (hf : 0 ≤ F)
    (hj : 0 ≤ J) (hl : 0 ≤ L) (hl' : L ≤ cap A B C D F K O)
    (x : Trap d 1 a z t c) (he : 0 ≤ e)
    (h₁ : e*(A+B+L) ≤ 1) (h₂ : e*(B+C) ≤ 1)
    (h₃ : e*(C+d*L+D+F) ≤ 1) (h₄ : e*(U+J+K+L) ≤ 1) :
    vec (a+e*(B*z-(A+L)*a-K)) (z+e*(A*a+D*t+J*c-(B+C)*z))
      (t+e*(C*z-(D+F)*t)) (-1+e*(L*a+K)) (1+e*(-O-J*c)) (c-e*((U+J)*c)) ∈ p.ball := by
  obtain ⟨pj,pb,py,py',cost⟩ := h.correction hj hf hl hl' x he h₄
  have ht := h.positive ha hb hc hd hf hl hl' (v := 0) le_rfl x he h₁ h₂ h₃
  simp only [sub_zero] at ht
  rw [← hp] at ht
  let j := K-O+L*a-J*c
  have tr : Trap p.d (1-e*(K+L*a)) _ _ _ (c-e*((U+J)*c+j*c+c*max 0 (O-U))) :=
    ⟨ht.a0,ht.z0,ht.t0,ht.mass,ht.upper,py,py'⟩
  have hm := p.corrected (q := e*(J*c-F*t)) (j := e*j) tr
    (mul_nonneg (mul_nonneg he pj) x.c0)
    (mul_le_of_le_one_right (mul_nonneg he pj) x.c1) (mul_nonneg he pb) (by
      rw [abs_mul,abs_of_nonneg he]
      unfold j
      linarith only [mul_le_mul_of_nonneg_left cost he])
  convert hm using 1
  unfold j
  congr 1 <;> ring

#print axioms Shape.pure_step
#print axioms Test.corner_step
end
end GlobalEnvZ.Success

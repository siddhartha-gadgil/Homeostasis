import NucleotideProject

namespace GlobalEnvZ.Nucleotide
open Nine
noncomputable section
namespace Shape
variable (p : Shape)

theorem pure_bound {b : ℝ} (hb : 0 ≤ b) : p.costOf (vec 0 0 0 0 0 b) ≤ p.ρ*b := by
  have eq : vec 0 0 0 0 0 b = b • pureC := by
    ext i; fin_cases i <;> simp [vec,pureC]
  rw [eq,p.scale,abs_of_nonneg hb]
  rw [mul_comm p.ρ]
  exact mul_le_mul_of_nonneg_left (p.extra_cost .pure) hb

theorem w_bound {w c : ℝ} (hw : 0 ≤ w) (hc : 0 ≤ c) (hc' : c ≤ w) :
    p.costOf (vec 0 0 0 0 w c) ≤ w := by
  have h : LiftedCone p.q (p.q-p.r) p.g p.s 0 0 0 0 w c :=
    ⟨le_rfl,by simp,by simp,le_rfl,hw,by simpa,hc'⟩
  simpa using p.cost_base h

theorem z_bound {z c : ℝ} (hc : 0 ≤ c) (hz : 0 ≤ z) (hc' : c ≤ p.q*z) :
    p.costOf (vec 0 (-z) 0 0 0 c) ≤ z := by
  have h : LiftedCone p.q (p.q-p.r) p.g p.s 0 z 0 0 0 (-c) :=
    ⟨le_rfl,by simpa using hz,by simp,le_rfl,le_rfl,
      by linarith,by linarith⟩
  rw [← p.neg,show -vec 0 (-z) 0 0 0 c = vec 0 z 0 0 0 (-c) by
    ext i; fin_cases i <;> simp [vec]]
  simpa using p.cost_base h

theorem pure_step {e U J : ℝ} (hj : 0 < J) (hu : 0 ≤ U) (he : 0 ≤ e)
    (h : e*(U+J) ≤ 1) :
    p.costOf (vec 0 (e*J) 0 0 (-(e*J)) (1-e*(U+J))) ≤ p.ρ := by
  let x := vec 0 0 0 0 0 (1-e*(U+J))
  let y := vec (-0) (-1) (-0) 0 1 0
  have hy : p.costOf y ≤ p.ρ :=
    p.extra_cost (.single ⟨le_rfl,zero_le_one,le_rfl,by norm_num⟩ le_rfl zero_le_one)
  have eq : vec 0 (e*J) 0 0 (-(e*J)) (1-e*(U+J)) = x + (-(e*J)) • y := by
    ext i; fin_cases i <;> simp [x,y,vec]
  rw [eq]
  apply (p.add _ _).trans
  have hp := mul_nonneg he hj.le
  rw [p.scale,abs_neg,abs_of_nonneg hp]
  apply (add_le_add (p.pure_bound (sub_nonneg.mpr h)) (mul_le_mul_of_nonneg_left hy hp)).trans
  linarith only [mul_nonneg (zero_le_one.trans p.rho) (mul_nonneg he hu)]

theorem signed_z (b : ℝ) : p.costOf (vec 0 b 0 0 0 0) ≤ |b| := by
  have h := p.z_bound (c := 0) le_rfl zero_le_one (by simpa using (p.rp.trans p.rq).le)
  rw [show vec 0 b 0 0 0 0 = (-b) • vec 0 (-1) 0 0 0 0 by
    ext i; fin_cases i <;> simp [vec],p.scale,abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg _) h

end Shape
open Success
variable {A B C D F U J K O d g s δ L a z t c e I G : ℝ}

theorem corner_step (h : Success.Test A B C D F U J K O d g s δ)
    (p : Nucleotide.Shape) (hp : p.d = d) (pot : Potential A B C D F J O p.u p.v p.ρ)
    (hjo : J ≤ O/2) (hfJ : F*d ≤ J)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) (hf : 0 ≤ F)
    (hj : 0 < J) (hl : 0 ≤ L) (hl' : L ≤ cap A B C D F K O)
    (hi : 0 ≤ I) (hg : 0 ≤ G)
    (x : Trap d 1 a z t c) (he : 0 ≤ e)
    (h₁ : e*(A+B+L) ≤ 1) (h₂ : e*(B+C) ≤ 1)
    (h₃ : e*(C+d*L+D+F) ≤ 1) (h₄ : e*(I+J+G+K+L) ≤ 1) :
    p.costOf (vec (a+e*(B*z-(A+L)*a-K)) (z+e*(A*a+D*t+J*c-(B+C)*z))
      (t+e*(C*z-(D+F)*t)) (-1+e*(L*a+K)) (1+e*(-O-J*c))
      (c-e*((I+J+G)*c))) ≤ 1-p.Z z t := by
  have ht := h.positive ha hb hc hd hf hl hl' (v := 0) le_rfl x he h₁ h₂ h₃
  simp only [sub_zero] at ht
  rw [← hp] at ht
  let l := K+L*a
  let j := l-O-J*c
  let y := c-e*((I+J+G)*c+j*c+c*O)
  have ho := hj.trans_le h.jo
  have la := mul_le_of_le_one_right hl (show a ≤ 1 by linarith [x.mass,x.t0,x.z0])
  have pj : 0 ≤ j := by
    unfold j l
    linarith [mul_le_of_le_one_right hj.le x.c1,h.reserve,mul_nonneg hl x.a0]
  have jc := mul_nonneg hj.le x.c0
  have bound : e*(I+J+G+j+O) ≤ 1 := (mul_le_mul_of_nonneg_left
    (by unfold j l; linarith : I+J+G+j+O ≤ I+J+G+K+L) he).trans h₄
  have py : 0 ≤ y := by unfold y; linarith only [mul_le_mul_of_nonneg_right bound x.c0]
  have upper : y ≤ 1-e*l := by
    have el : e*l ≤ 1 := (mul_le_mul_of_nonneg_left (by unfold l; linarith) he).trans h₄
    have hx : l ≤ I+J+G+j+O := by unfold j; linarith [mul_le_of_le_one_right hj.le x.c1]
    unfold y
    linarith only [mul_nonneg (sub_nonneg.mpr el) (sub_nonneg.mpr x.c1),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx x.c0) he]
  have tr : Trap p.d (1-e*l) _ _ _ y := ⟨ht.a0,ht.z0,ht.t0,ht.mass,ht.upper,py,upper⟩
  have w := p.w_bound (mul_nonneg he pj) (mul_nonneg (mul_nonneg he pj) x.c0)
    (mul_le_of_le_one_right (mul_nonneg he pj) x.c1)
  have costs := add_le_add (add_le_add (add_le_add (p.cost_trap tr) w)
    (p.signed_z (e*(J*c-F*t)))) (p.pure_bound (mul_nonneg he (mul_nonneg x.c0 ho.le)))
  have sum := (p.add _ _).trans ((add_le_add
    ((p.add _ _).trans (add_le_add (p.add _ _) le_rfl)) le_rfl).trans costs)
  have ft : F*t ≤ J := by linarith only [mul_le_mul_of_nonneg_left x.upper hf,hfJ]
  have pay := pot.top ho hjo x.c1 ft
  have result := sum.trans (show _ ≤ 1-p.Z z t by
    unfold Shape.Z j
    rw [abs_mul,abs_of_nonneg he]
    linarith only [pot.increment x.mass e,mul_le_mul_of_nonneg_left pay he])
  convert result using 1
  congr 1
  ext i
  fin_cases i <;> simp [vec,y,j,l] <;> ring_nf!
  simp

#print axioms corner_step
end
end GlobalEnvZ.Nucleotide

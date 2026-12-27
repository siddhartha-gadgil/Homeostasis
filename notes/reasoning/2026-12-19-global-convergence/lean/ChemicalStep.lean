import ChemicalCost
import SuccessStep

namespace GlobalEnvZ.Chemical
open Nine Success
noncomputable section

theorem signed_z (p : Success.Shape) {q z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ max (-q) 0) :
    p.costOf (vec 0 q 0 0 0 z) ≤ |q| := by
  rcases le_total q 0 with h|h
  · rw [max_eq_left (neg_nonneg.mpr h)] at hz'
    simpa [abs_of_nonpos h] using p.z_bound hz hz'
  · rw [max_eq_right (neg_nonpos.mpr h)] at hz'
    have he := hz.antisymm hz'
    rw [← he,abs_of_nonneg h]
    have hc : Success.Cone p.δ p.g p.s 0 q 0 0 0 0 :=
      ⟨le_rfl,by simpa,by simp,le_rfl,le_rfl,by linarith [mul_nonneg p.delta.le h],le_rfl⟩
    simpa using p.cost_base hc

theorem corrected (p : Success.Shape) {a z t w c q j b r u : ℝ} (ht : Trap p.d w a z t c)
    (hb : 0 ≤ b) (hb' : b ≤ j) (hu : 0 ≤ u) (hu' : u ≤ max (-q) 0)
    (hr : 0 ≤ r) (hc : w+j+|q|+r ≤ 1) :
    vec a (z+q) t (-w) (w+j) (c+b+u+r) ∈ p.ball := by
  have costs := add_le_add (add_le_add (add_le_add (p.cost_trap ht)
    (p.w_bound (hb.trans hb') hb hb')) (signed_z p hu hu')) (p.pure_bound hr)
  have sum := (p.add _ _).trans ((add_le_add
    ((p.add _ _).trans (add_le_add (p.add _ _) le_rfl)) le_rfl).trans costs)
  convert p.member (sum.trans hc) using 1
  ext i
  fin_cases i <;> simp [vec]

variable {A B C D F U J K O d g s δ L a z t c e I v : ℝ}

theorem corner_step (h : Success.Test A B C D F U J K O d g s δ)
    (p : Success.Shape) (hp : p.d = d)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) (hf : 0 ≤ F)
    (hj : 0 ≤ J) (hl : 0 ≤ L) (hl' : L ≤ cap A B C D F K O)
    (hi : 0 ≤ I) (hv : 0 ≤ v)
    (x : Trap d 1 a z t c) (he : 0 ≤ e)
    (h₁ : e*(A+B+L) ≤ 1) (h₂ : e*(B+C) ≤ 1)
    (h₃ : e*(C+d*L+D+F) ≤ 1) (h₄ : e*(I+J) ≤ 1)
    (h₅ : e*(K+L) ≤ 1) (h₆ : e*v ≤ 1) :
    vec (a+e*(B*z-(A+L)*a-K)) (z+e*(A*a+D*t+J*c-(B+C)*z))
      (t+e*(C*z-(D+F)*t)) (-1+e*(L*a+K)) (1+e*(-O-J*c))
      (c-e*((I+J)*c-v*(1-c))) ∈ p.ball := by
  have ht := h.positive ha hb hc hd hf hl hl' (v := 0) le_rfl x he h₁ h₂ h₃
  simp only [sub_zero] at ht
  rw [← hp] at ht
  have la := mul_le_of_le_one_right hl (show a ≤ 1 by linarith [x.mass,x.t0,x.z0])
  have ft := (mul_le_of_le_one_right hf (show t ≤ 1 by linarith [x.mass,x.a0,x.z0])).trans h.transfer
  have hw : e*(K+L*a) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) he).trans h₅
  have hlower : O+J*c ≤ K+L*a := by
    linarith [mul_le_of_le_one_right hj x.c1,h.reserve,mul_nonneg hl x.a0]
  obtain ⟨i,b,u,r,pi,bi,pb,bb,pu,bu,pr,eq,cost⟩ :=
    top_lift hi hj hv he x.c0 x.c1 (mul_nonneg hf x.t0) ft hlower h₄ hw h₆
  have tr : Trap p.d (1-e*(K+L*a)) _ _ _ i :=
    ⟨ht.a0,ht.z0,ht.t0,ht.mass,ht.upper,pi,bi⟩
  have hm := corrected p tr pb bb pu bu pr cost
  rw [eq] at hm
  convert hm using 1
  congr 1 <;> ring

#print axioms corner_step
end
end GlobalEnvZ.Chemical

import NineGlobal

namespace GlobalEnvZ.Nine
noncomputable section
variable {k : Rates}

theorem frozen_drift (hk : Config k) (G H M : ℝ) (x : X) :
    hk.shape.W (frozen k (Lmax k) G H M x) = hk.shape.β*M*(-x 3-x 4) := by
  have he := hk.drift (Lmax k) x
  simp only [sub_self,mul_zero,zero_mul] at he
  rw [frozen_apply]
  simp [Shape.W,update,vec] at he ⊢
  linarith! only [he]

private theorem scalar {a z t h c r A B C D F O U J G H : ℝ}
    (hA : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D) (hf : 0 < F)
    (ho : 0 < O) (hu : 0 < U) (hj : 0 < J) (hg : 0 ≤ G) (hh : 0 < H)
    (hy : -h-c-r = 0) (hz : B*z = A*a) (ht : (D+F)*t = C*z)
    (he : J*c = F*t) (hw : O*h = J*c)
    (eq : G*(-a-z-t-h-c)+H*r = (U+J)*c) :
    a = 0 ∧ z = 0 ∧ t = 0 ∧ h = 0 ∧ c = 0 ∧ r = 0 := by
  have ha : a = 0 := by
    rcases lt_trichotomy 0 a with hp|hp|hp
    · have hz' := pos_of_mul_pos_right (hz.symm ▸ mul_pos hA hp : 0 < B*z) hb.le
      have ht' := pos_of_mul_pos_right (ht.symm ▸ mul_pos hc hz' : 0 < (D+F)*t) (add_pos hd hf).le
      have hc' := pos_of_mul_pos_right (he.symm ▸ mul_pos hf ht' : 0 < J*c) hj.le
      have hf' := pos_of_mul_pos_right (hw.symm ▸ mul_pos hj hc' : 0 < O*h) ho.le
      linarith only [eq,mul_nonpos_of_nonneg_of_nonpos hg (show -a-z-t-h-c ≤ 0 by linarith),
        mul_neg_of_pos_of_neg hh (show r < 0 by linarith),mul_pos (add_pos hu hj) hc']
    · exact hp.symm
    · have hz' := neg_of_mul_neg_right (hz.symm ▸ mul_neg_of_pos_of_neg hA hp : B*z < 0) hb.le
      have ht' := neg_of_mul_neg_right
        (ht.symm ▸ mul_neg_of_pos_of_neg hc hz' : (D+F)*t < 0) (add_pos hd hf).le
      have hc' := neg_of_mul_neg_right (he.symm ▸ mul_neg_of_pos_of_neg hf ht' : J*c < 0) hj.le
      have hf' := neg_of_mul_neg_right (hw.symm ▸ mul_neg_of_pos_of_neg hj hc' : O*h < 0) ho.le
      linarith only [eq,mul_nonneg hg (show 0 ≤ -a-z-t-h-c by linarith),
        mul_pos hh (show 0 < r by linarith),mul_neg_of_pos_of_neg (add_pos hu hj) hc']
  rw [ha,mul_zero] at hz
  have h₁ := (mul_eq_zero.mp hz).resolve_left hb.ne'
  rw [h₁,mul_zero] at ht
  have h₂ := (mul_eq_zero.mp ht).resolve_left (add_pos hd hf).ne'
  rw [h₂,mul_zero] at he
  have h₄ := (mul_eq_zero.mp he).resolve_left hj.ne'
  rw [h₄,mul_zero] at hw
  have h₃ := (mul_eq_zero.mp hw).resolve_left ho.ne'
  exact ⟨ha,h₁,h₂,h₃,h₄,by linarith⟩

theorem injective (hk : Config k) {G H M : ℝ} (hg : 0 ≤ G) (hh : 0 < H) (hm : 0 < M) :
    Function.Injective (frozen k (Lmax k) G H M) := by
  intro x y he
  have hz := sub_eq_zero.mpr he
  rw [← map_sub] at hz
  apply sub_eq_zero.mp
  generalize x-y = w at *
  change frozen k (Lmax k) G H M w = 0 at hz
  have hβ : 0 < hk.shape.β := div_pos (hk.pos 10) (add_pos (hk.pos 9) (hk.pos 10))
  have hd := frozen_drift hk G H M w
  rw [hz,show hk.shape.W 0 = 0 by simp [Shape.W]] at hd
  have hy := (mul_eq_zero.mp hd.symm).resolve_left (mul_pos hβ hm).ne'
  rw [frozen_apply] at hz
  have e := fun i => congrFun hz i
  simp [Fin.forall_fin_succ,base,vec,update,-mul_eq_zero] at e
  obtain ⟨e₀,e₁,e₂,e₃,e₄,e₅⟩ := e
  have h := scalar (a := w 0) (z := w 1) (t := w 2) (c := w 5) (r := w 4-w 5) (h := w 3) (hk.pos 0)
    (hk.pos 1) (hk.pos 2) (hk.pos 3) (hk.pos 4) (hk.pos 10) (hk.pos 6) (hk.pos 7)
    hg hh (by linarith only [hy]) (by linarith!) (by linarith!) (by linarith!) (by linarith!) (by linarith!)
  obtain ⟨_,_,_,_,_,_⟩ := h
  ext i
  fin_cases i <;> simp <;> linarith

#print axioms injective
end
end GlobalEnvZ.Nine

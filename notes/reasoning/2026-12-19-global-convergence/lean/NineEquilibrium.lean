import NineKernel

namespace GlobalEnvZ.Nine
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set
noncomputable section

variable {k : Fin 11 → ℝ} {E R : ℝ}

theorem setpoint (hk : Witness k) : Growth.Y k = Lmax k/k 8 := by
  have h8 := hk.pos 8
  have h1 := hk.pos 1
  have h3 := hk.pos 3
  have h4 := hk.pos 4
  have h10 := hk.pos 10
  unfold Growth.Y envzACRValue Lmax cap K
  field_simp

theorem threshold_pos (hk : Witness k) : 0 < Growth.Y k := by
  have hp := hk.pos
  unfold Growth.Y envzACRValue
  exact div_pos (mul_pos (mul_pos (mul_pos (hp 0) (hp 2)) (hp 4)) (add_pos (hp 9) (hp 10)))
    (mul_pos (mul_pos (mul_pos (hp 1) (add_pos (hp 3) (hp 4))) (hp 8)) (hp 10))

private theorem root {w v u E R : ℝ} (hw : 0 < w) (hu : 0 < u)
    (he : 0 < E) (hr : 0 < R) :
    ∃ a p r : ℝ, 0 < a ∧ 0 < p ∧ 0 < r ∧ w*a+p = E ∧ v*a+r = R ∧ p*r = u*a := by
  let P := fun a => u*a-(E-w*a)*(R-v*a)
  have h0 : P 0 < 0 := by simpa [P] using mul_pos he hr
  have h1 : 0 < P (E/w) := by
    simp only [P,mul_div_cancel₀ _ hw.ne',sub_self,zero_mul,sub_zero]
    positivity
  obtain ⟨a,⟨ha,hb⟩,eq⟩ := intermediate_value_Icc (div_pos he hw).le
    (show ContinuousOn P _ by unfold P; fun_prop) ⟨h0.le,h1.le⟩
  have ha' := ha.lt_of_ne (by rintro rfl; linarith)
  have hb' := hb.lt_of_ne (by intro h; rw [h] at eq; linarith)
  have hp : 0 < E-w*a := by linarith [(lt_div_iff₀ hw).mp hb']
  have hm : (E-w*a)*(R-v*a) = u*a := (sub_eq_zero.mp eq).symm
  exact ⟨a,E-w*a,R-v*a,ha',hp,pos_of_mul_pos_right (hm.symm ▸ mul_pos hu ha') hp.le,
    by ring,by ring,hm⟩

theorem closed_exists_pos (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : Growth.Y k < R) :
    ∃ x : Species, Growth.PositiveSteady k 0 E R x ∧ envzCons x = ![E,R] := by
  have hp0 := hk 0
  let b := k 0/k 1
  let d := k 2*b/(k 3+k 4)
  let j := k 4*d/k 7
  let o := k 4*d/k 10
  let u := (k 6+k 7)*j/k 5
  have hp2 := hk 2
  have hp4 := hk 4
  have hp9 := hk 9
  have hp1 := hk 1
  have hp3 := hk 3
  have hp5 := hk 5
  have hp6 := hk 6
  have hp7 := hk 7
  have hp8 := hk 8
  have hp10 := hk 10
  have hb : 0 < b := by unfold b; positivity
  have hd : 0 < d := by unfold d; positivity
  have hj : 0 < j := by unfold j; positivity
  have ho : 0 < o := by unfold o; positivity
  have hu : 0 < u := by unfold u; positivity
  have hl := Growth.Y_pos hk
  obtain ⟨a,p,r,ha,hp',hr',hE,hR,hm⟩ := root
    (by positivity : 0 < 1+b+d+j+o) (v := j+o) hu he (sub_pos.mpr hr)
  let x : Species := ![a,b*a,d*a,p,r,j*a,Growth.Y k,o*a]
  have h₁ : k 1*(b*a) = k 0*a := by unfold b; field_simp
  have h₂ : (k 3+k 4)*(d*a) = k 2*(b*a) := by unfold d; field_simp
  have h₃ : k 7*(j*a) = k 4*(d*a) := by unfold j; field_simp
  have h₄ : k 10*(o*a) = k 4*(d*a) := by unfold o; field_simp
  have h₅ : k 5*p*r = (k 6+k 7)*(j*a) := by
    rw [mul_assoc,hm]
    unfold u
    field_simp
  have h₆ : k 8*a*Growth.Y k = (k 9+k 10)*(o*a) := by
    unfold o d b Growth.Y envzACRValue
    field_simp
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · intro i
    fin_cases i <;> simp [x] <;> positivity
  · intro i
    fin_cases i <;> simp [envz_field,x] <;>
      linarith only [h₁,h₂,h₃,h₄,h₅,h₆]
  · ext i
    fin_cases i <;> simp [envzCons,x] <;> linarith only [hE,hR]

theorem closed_exists (hk : Witness k) (he : 0 < E) (hr : Growth.Y k < R) :
    ∃ x : Species, Growth.PositiveSteady k 0 E R x ∧ envzCons x = ![E,R] :=
  closed_exists_pos hk.pos he hr

#print axioms closed_exists_pos
#print axioms closed_exists
end
end GlobalEnvZ.Nine

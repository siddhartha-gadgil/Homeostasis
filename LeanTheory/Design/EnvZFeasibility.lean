/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZInterior

/-! # The threshold is exactly the lower boundary of feasible OmpR totals -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Growth

theorem closed_feasible {k : Fin 11 → ℝ} {E I : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) :
    (∃ x, envzNet.IsPosSteadyState k x ∧
      x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E ∧ x 4 + x 5 + x 6 + x 7 = I) ↔ Y k < I := by
  constructor
  · rintro ⟨x,hx,_,rfl⟩
    rw [Y,← envz_steady_OmpRP hk hx]
    linarith [hx.1 4,hx.1 5,hx.1 7]
  intro hi
  obtain ⟨a,ha,hp,eq⟩ := interior_base hk he hi
  rw [input_zero hk E ha] at eq
  have hb := (closed_pos hk).2.2
  let r := beta k*a/(E-width k*a)
  have hr : 0 < r := div_pos (mul_pos hb ha) hp
  let x := envzSteady k a r
  have := hk 1; have := hk 3; have := hk 4; have := hk 5; have := hk 7
  have := hk 8; have := hk 9; have := hk 10
  have h57 : x 5+x 7 = alpha k*a := by
    simp only [x,envzSteady,Matrix.cons_val,alpha,H,b,Y,envzACRValue,add_zero]
    field_simp
    ring
  have h3 : x 3 = E-width k*a := by
    have h : x 3*r = beta k*a := by
      simp only [x,envzSteady,Matrix.cons_val,beta,n,b,H,Y,envzACRValue,add_zero]
      field_simp
    apply mul_right_cancel₀ hr.ne'
    rw [h,mul_div_cancel₀ _ hp.ne']
  have hw : x 0+x 1+x 2+alpha k*a = width k*a := by
    simp only [x,envzSteady,Matrix.cons_val,width,alpha,U,V,zero_mul,add_zero,
      div_eq_mul_inv,mul_inv_rev]
    ring
  refine ⟨x,envz_isPosSteadyState hk ha hr,by linarith,?_⟩
  rw [show x 4 = r from rfl,show x 6 = Y k from rfl]
  change Y k+alpha k*a+r = I at eq
  linarith

end LeanTheory.CRN.Design.Growth

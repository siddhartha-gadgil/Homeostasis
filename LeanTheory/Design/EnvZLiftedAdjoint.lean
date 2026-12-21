/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedSeparation

/-! # The negative lobe of a two-stage response -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

open Real

variable {a o : ℝ}

/-- A secant of the exponential family, including a repeated rate. -/
def response (a o t : ℝ) :=
  if a = o then (1 + a * t) * exp (a * t)
  else (a * exp (a * t) - o * exp (o * t)) / (a - o)

def slope (a o t : ℝ) := a * exp (a * t) + o * response a o t

theorem response_deriv (a o t : ℝ) :
    HasDerivAt (response a o) (slope a o t) t := by
  have ha := (hasDerivAt_id' t).const_mul a
  have ho := (hasDerivAt_id' t).const_mul o
  unfold slope response
  by_cases h : a = o
  · subst o
    simp only [ite_true]
    convert (ha.const_add 1).mul ha.exp using 1
    ring
  simp only [h,ite_false]
  convert ((ha.exp.const_mul a).sub (ho.exp.const_mul o)).div_const (a - o) using 1
  have hn := sub_ne_zero.mpr h
  field_simp
  ring

theorem response_zero (a o : ℝ) : response a o 0 = 1 := by
  unfold response
  split
  · simp
  · rename_i h
    simp [div_self (sub_ne_zero.mpr h)]

private theorem secant (f df : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (df x) x) (hn : a ≠ o) :
    ∃ x, min a o ≤ x ∧ (f a - f o) / (a - o) = df x := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  rcases lt_or_gt_of_ne hn with h|h
  · obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f df h hc.continuousOn (fun t _ => hd t)
    refine ⟨x,(min_le_left _ _).trans hx.1.le,?_⟩
    rw [he,← neg_div_neg_eq,neg_sub,neg_sub]
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f df h hc.continuousOn (fun t _ => hd t)
  exact ⟨x,(min_le_right _ _).trans hx.1.le,he.symm⟩

theorem response_floor (a o t : ℝ) : -exp (-2) ≤ response a o t := by
  have h (x : ℝ) : -exp (-2) ≤ (1 + x * t) * exp (x * t) := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-2 - x * t)) (exp_pos (x * t)).le
    rw [← exp_add,sub_add_cancel] at hh
    linarith only [hh]
  unfold response
  split
  · exact h a
  rename_i hn
  obtain ⟨x,_,he⟩ := secant (fun x => x * exp (x * t))
    (fun x => (1 + x * t) * exp (x * t)) (fun x => by
      convert (hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul_const t).exp using 1
      ring) hn
  exact he.symm ▸ h x

theorem slope_left (ha : 0 < a) (ho : 0 < o) :
    ∃ t : ℝ, t < 0 ∧ slope a o t ≤ 0 := by
  let t := -2 / min a o
  have hm := lt_min ha ho
  have ht : t < 0 := div_neg_of_neg_of_pos (by norm_num) hm
  refine ⟨t,ht,?_⟩
  have h (x : ℝ) (hx : min a o ≤ x) : (2 + x * t) * x * exp (x * t) ≤ 0 := by
    have he := mul_le_mul_of_nonpos_right hx ht.le
    rw [show min a o * t = -2 from mul_div_cancel₀ _ hm.ne'] at he
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [he]) (hm.le.trans hx)) (exp_pos _).le
  unfold slope response
  split
  · rename_i he
    subst o
    linarith only [h a (min_le_left _ _)]
  rename_i hn
  obtain ⟨x,hx,he⟩ := secant (fun x => x ^ 2 * exp (x * t))
    (fun x => (2 + x * t) * x * exp (x * t)) (fun x => by
      convert ((hasDerivAt_id' x).pow 2).mul ((hasDerivAt_id' x).mul_const t).exp using 1
      simp only [Pi.pow_apply]
      ring) hn
  apply le_trans _ (h x hx)
  apply le_of_eq
  rw [← he]
  have hv := sub_ne_zero.mpr hn
  field_simp
  ring


theorem crossing (ha : 0 < a) (ho : 0 < o) :
    ∃ t : ℝ, t < 0 ∧ slope a o t = 0 ∧ ∀ s ∈ Icc t 0, 0 ≤ slope a o s := by
  obtain ⟨l,hl,hs⟩ := slope_left ha ho
  have hc : Continuous (response a o) :=
    continuous_iff_continuousAt.mpr fun x => (response_deriv a o x).continuousAt
  have hd : Continuous (slope a o) := by unfold slope; fun_prop
  have h₀ : 0 < slope a o 0 := by simpa [slope,response_zero] using add_pos ha ho
  have hx := intermediate_value_Icc hl.le hd.continuousOn (show (0:ℝ) ∈ _ from ⟨hs,h₀.le⟩)
  obtain ⟨x,hx,he⟩ := hx
  have hk : IsCompact (Icc l 0 ∩ {x | slope a o x = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hd continuous_const)
  obtain ⟨t,⟨ht,ht'⟩,hm⟩ := hk.exists_isMaxOn ⟨x,hx,he⟩ continuous_id.continuousOn
  refine ⟨t,lt_of_le_of_ne ht.2 ?_,ht',?_⟩
  · intro h
    subst t
    exact h₀.ne ht'.symm
  intro s hs
  by_contra! hn
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hs.2 hd.continuousOn ⟨hn.le,h₀.le⟩
  have hzt : z ≤ t := hm (show z ∈ Icc l 0 ∩ {x | slope a o x = 0} from
    ⟨⟨(ht.1.trans hs.1).trans hz.1,hz.2⟩,hz'⟩)
  have hsz := le_antisymm hz.1 (hzt.trans hs.1)
  exact hn.ne (hsz ▸ hz' : slope a o s = 0)


open Filter

/-- A bounded complete solution has no free exponential transient. -/
theorem past_cap {f u : ℝ → ℝ} {C B : ℝ} (ha : 0 < a)
    (hb : ∀ t, f t ≤ B) (hu : ∀ t, u t ≤ C)
    (hd : ∀ t, HasDerivAt f (u t - a * f t) t) (t : ℝ) : a * f t ≤ C := by
  let F := fun x => exp (a*x) * (a * f x - C)
  have hn (x : ℝ) : HasDerivAt F (exp (a*x) * a * (u x - C)) x := by
    convert ((hasDerivAt_id' x).const_mul a).exp.mul (((hd x).const_mul a).sub_const C)
      using 1
    ring
  have he : Antitone F := antitone_of_deriv_nonpos
    (fun x => (hn x).differentiableAt) (fun x => by
      rw [(hn x).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (exp_pos _) ha).le (sub_nonpos.mpr (hu x)))
  have ht : Tendsto (fun x => exp (a*x) * (a * B - C)) atBot (nhds 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ha)).mul_const (a * B - C)
  have hl : F t ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_le_atBot t] with x hx
    exact (he hx).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (mul_le_mul_of_nonneg_left (hb x) ha.le) (le_refl C)) (exp_pos _).le)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hl (exp_pos _))

theorem past_abs {f u : ℝ → ℝ} {C B : ℝ} (ha : 0 < a)
    (hb : ∀ t, |f t| ≤ B) (hu : ∀ t, |u t| ≤ C)
    (hd : ∀ t, HasDerivAt f (u t - a * f t) t) (t : ℝ) : a * |f t| ≤ C := by
  rw [← abs_of_pos ha,← abs_mul,abs_le]
  refine ⟨?_,past_cap ha (fun s => (abs_le.mp (hb s)).2) (fun s => (abs_le.mp (hu s)).2) hd t⟩
  have h := past_cap (f := fun s => -f s) (u := fun s => -u s) (B := B) (C := C) ha
    (fun s => neg_le.mp (abs_le.mp (hb s)).1) (fun s => neg_le.mp (abs_le.mp (hu s)).1)
    (fun s => by convert (hd s).neg using 1; ring) t
  linarith only [h]


/-- Pair a complete solution with the adjoint only as far as the
last zero of the response derivative. -/
theorem adjoint_bound {L : ℝ} {X e G : ℝ → ℝ}
    (ha : 0 < a) (ho : 0 < o) (hm : 0 < m) (hl : 0 ≤ L)
    (hG : ∀ t, G t ≤ L) (hv : ∀ t, o * X t - a * e t ≤ a * L)
    (hx : ∀ t, HasDerivAt X (a * (G t - e t) - (m + a) * X t) t)
    (he : ∀ t, HasDerivAt e (o * (G t - e t) - m * e t) t) :
    X 0 + e 0 ≤ (1 + 2 * exp (-2)) * L := by
  obtain ⟨t,ht,hs,hp⟩ := crossing ha ho
  let F := fun x => exp (m*x) * (exp (a*x) * X x + response a o x * e x) - response a o x * L
  let D := fun x => slope a o x * (exp (m*x) * G x - L)
  have hd (x : ℝ) : HasDerivAt F (D x) x := by
    have hq := response_deriv a o x
    have hh := ((hasDerivAt_id' x).const_mul a).exp.mul (hx x)
    convert (((hasDerivAt_id' x).const_mul m).exp.mul
      (hh.add (hq.mul (he x)))).sub (hq.mul_const L) using 1
    unfold D slope
    simp only [Pi.add_apply,Pi.mul_apply]
    ring
  obtain ⟨x,hx',hd'⟩ := exists_hasDerivAt_eq_slope F D ht
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have hE (z : ℝ) (hz : z ≤ 0) : exp (m*z) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hm.le hz)
  have hD : D x ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (hp x (Ioo_subset_Icc_self hx'))
    exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (hG x) (exp_pos _).le).trans
      (mul_le_of_le_one_left hl (hE x hx'.2.le)))
  rw [hd',div_nonpos_iff] at hD
  have hF : F 0 ≤ F t := sub_nonpos.mp (hD.resolve_left
    (fun h => (not_le.mpr (sub_pos.mpr ht)) h.2)).1
  unfold slope at hs
  have hq : response a o t ≤ 0 := by
    apply le_of_mul_le_mul_left _ ho
    linarith only [hs,mul_pos ha (exp_pos (a*t))]
  have hu : exp (a*t) * X t + response a o t * e t ≤ -response a o t * L := by
    apply le_of_mul_le_mul_left _ ho
    linarith only [mul_le_mul_of_nonneg_left (hv t) (exp_pos (a*t)).le,
      congrArg (fun z => z * L) hs,congrArg (fun z => z * e t) hs]
  have hw := (mul_le_mul_of_nonneg_left hu (exp_pos (m*t)).le).trans
    (mul_le_of_le_one_left (mul_nonneg (neg_nonneg.mpr hq) hl) (hE t ht.le))
  simp only [F,mul_zero,exp_zero,response_zero,one_mul] at hF
  linarith only [hF,hw,mul_le_mul_of_nonneg_right (response_floor a o t) hl]


/-- Absolute gain, including the coincident-rate case. -/
theorem response_bound {L B : ℝ} {X e G : ℝ → ℝ}
    (ha : 0 < a) (ho : 0 < o) (hm : 0 < m) (hl : 0 ≤ L)
    (hG : ∀ t, |G t| ≤ L) (hb : ∀ t, |X t| ≤ B) (he' : ∀ t, |e t| ≤ L)
    (hx : ∀ t, HasDerivAt X (a * (G t - e t) - (m + a) * X t) t)
    (he : ∀ t, HasDerivAt e (o * (G t - e t) - m * e t) t) :
    |X 0 + e 0| ≤ (1 + 2 * exp (-2)) * L := by
  have hv (t : ℝ) : |o * X t - a * e t| ≤ a * L := by
    have h := past_abs (f := fun z => o * X z - a * e z) (u := fun z => -a^2 * e z)
      (B := o * B + a * L) (C := a ^ 2 * L) (add_pos ha hm)
      (fun z => by
        apply (abs_sub _ _).trans
        rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos ho]
        exact add_le_add (mul_le_mul_of_nonneg_left (hb z) ho.le)
          (mul_le_mul_of_nonneg_left (he' z) ha.le))
      (fun z => by
        rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg a)]
        exact mul_le_mul_of_nonneg_left (he' z) (sq_nonneg a))
      (fun z => by
        convert ((hx z).const_mul o).sub ((he z).const_mul a) using 1
        ring) t
    apply le_of_mul_le_mul_left _ ha
    linarith only [h,mul_nonneg hm.le (abs_nonneg (o * X t - a * e t))]
  rw [abs_le]
  refine ⟨?_,adjoint_bound ha ho hm hl (fun t => (abs_le.mp (hG t)).2)
    (fun t => (abs_le.mp (hv t)).2) hx he⟩
  have h := adjoint_bound (X := fun t => -X t) (e := fun t => -e t) (G := fun t => -G t)
    ha ho hm hl (fun t => neg_le.mp (abs_le.mp (hG t)).1)
    (fun t => by linarith only [(abs_le.mp (hv t)).1])
    (fun t => by convert (hx t).neg using 1; ring)
    (fun t => by convert (he t).neg using 1; ring)
  linarith only [h]

end LeanTheory.CRN.Design.Critical.Lifted

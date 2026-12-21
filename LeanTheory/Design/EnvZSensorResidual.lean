/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSensorGain
public import LeanTheory.Design.EnvZResidual

/-! # Uniform perturbation of the sensor gain

Compactify the frequency and normalize all amplitudes together.
Any strict relaxation of the gain absorbs additive row errors.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

open Metric

/-- Six deviations and the two substrate inputs. -/
abbrev Mode := Spectrum × ℂ × ℂ

/-- Right hand side from the two perturbed fluxes. -/
def forcing (k : Chain) (w : Fin 6 → ℝ) (a b : ℂ) : Spectrum :=
  let H := (k.H : ℂ) * w 1 * a
  let P := (k.g : ℂ) * w 4 * b
  ![0,-H,H,0,P,-P]

/-- Homogeneous residual for the frequency pair (time scale, frequency). -/
def errors (k : Chain) (w : Fin 6 → ℝ) (m : ℝ) (p : ℝ × ℝ) (z : Mode) : Spectrum :=
  (p.1 : ℂ) • (balance k m z.1 - forcing k w z.2.1 z.2.2) +
    ((p.2 : ℂ) * Complex.I) • z.1

/-- Deficit in a single coordinate relative to a candidate upper gain. -/
def slack (w : Fin 6 → ℝ) (c : ℝ) (i : Fin 6) (z : Mode) :=
  c * (‖z.2.1‖ + ‖z.2.2‖) * w i - ‖z.1 i‖

theorem errors_scale (k : Chain) (w : Fin 6 → ℝ) (m a b : ℝ) (p : ℝ × ℝ) (z : Mode) :
    errors k w m (a • p) (b • z) = (a * b) • errors k w m p z := by
  have hf : forcing k w (b • z.2.1) (b • z.2.2) = (b : ℂ) • forcing k w z.2.1 z.2.2 := by
    funext i
    fin_cases i <;> simp only [forcing,Pi.smul_apply,Complex.real_smul,smul_eq_mul,
      Fin.isValue,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] <;> ring
  simp only [errors,Prod.smul_fst,Prod.smul_snd,hf]
  simp only [smul_eq_mul,Complex.ofReal_mul,
    ← Complex.coe_smul, map_smul, smul_sub,smul_add,smul_smul]
  module

variable {k : Chain} {w : Fin 6 → ℝ} {m c : ℝ}

/-- An exact finite mode satisfies the two-column bound. -/
theorem exact_mode (hm : 0 ≤ m) (hw : Weights k m w) (ω : ℝ) (z : Mode)
    (he : errors k w m (1, ω) z = 0) (hz : mass z.1 = 0) (i : Fin 6) :
    ‖z.1 i‖ ≤ 1.011 * (‖z.2.1‖ + ‖z.2.2‖) * w i := by
  let s := (m : ℂ) + (ω : ℂ) * Complex.I
  have hs : s.re = m := by simp [s]
  have hd : Driven k s w z.1 z.2.1 z.2.2 := by
    refine ⟨?_,?_,?_,?_,?_,?_,hz⟩
    all_goals
      have e (j : Fin 6) := congrFun he j
    all_goals unfold s
    · have h := e 0
      norm_num [errors,balance,forcing] at h
      linear_combination h
    · have h := e 1
      norm_num [errors,balance,forcing] at h
      linear_combination h
    · have h := e 2
      norm_num [errors,balance,forcing] at h
      linear_combination h
    · have h := e 3
      norm_num [errors,balance,forcing] at h
      linear_combination h
    · have h := e 4
      norm_num [errors,balance,forcing] at h
      linear_combination h
    · have h := e 5
      norm_num [errors,balance,forcing] at h
      linear_combination h
  obtain ⟨x,y,hxy,hx,hy⟩ := sensor_gain (hs.symm ▸ hm) (by rw [hs]; exact hw) hd
  rw [hxy,Pi.add_apply, mul_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hx i) (hy i))


/-- Strict gain on the error-free locus of the compactification,
including the point at infinity. -/
theorem positive_slack (hm : 0 ≤ m) (hw : Weights k m w) (hc : 1.011 < c)
    (i : Fin 6) (p : ℝ × ℝ) (z : Mode) (hp : p ≠ 0) (hz : z ≠ 0)
    (he : errors k w m p z = 0) (ht : mass z.1 = 0) : 0 < slack w c i z := by
  have h (j : Fin 6) : ‖z.1 j‖ ≤ 1.011 * (‖z.2.1‖ + ‖z.2.2‖) * w j := by
    by_cases hp' : p.1 = 0
    · have hn : p.2 ≠ 0 := fun h => hp (Prod.ext hp' h)
      simp only [errors,hp',Complex.ofReal_zero,zero_smul,zero_add] at he
      have he' := (smul_eq_zero.mp he).resolve_left
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hn) Complex.I_ne_zero)
      rw [he',Pi.zero_apply,norm_zero]
      have := hw.pos j
      positivity
    · apply exact_mode hm hw (p.2 / p.1) z _ ht j
      have hh := errors_scale k w m p.1⁻¹ 1 p z
      rw [he,smul_zero,one_smul] at hh
      rw [show p.1⁻¹ • p = (1,p.2 / p.1) by
        ext <;> simp [div_eq_mul_inv,inv_mul_cancel₀ hp',mul_comm]] at hh
      exact hh
  have hu : 0 < ‖z.2.1‖ + ‖z.2.2‖ := by
    by_contra! hn
    have ha := norm_le_zero_iff.mp (show ‖z.2.1‖ ≤ 0 by linarith [norm_nonneg z.2.2])
    have hb := norm_le_zero_iff.mp (show ‖z.2.2‖ ≤ 0 by linarith [norm_nonneg z.2.1])
    apply hz
    apply Prod.ext _ (Prod.ext ha hb)
    funext j
    simpa [ha,hb] using h j
  exact sub_pos.mpr ((h i).trans_lt
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hc hu) (hw.pos i)))

/-- Uniform control by the two applied inputs and a linear charge for row errors. -/
theorem robust_gain (hm : 0 ≤ m) (hw : Weights k m w) (hc : 1.011 < c) (i : Fin 6) :
    ∃ M : ℝ, 0 < M ∧ ∀ (ω : ℝ) (z : Mode), mass z.1 = 0 →
      ‖z.1 i‖ ≤ c * (‖z.2.1‖ + ‖z.2.2‖) * w i + M * ‖errors k w m (1, ω) z‖ := by
  let K := sphere (0 : ℝ × ℝ) 1 ×ˢ sphere (0 : Mode) 1
  have hK : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hn : K.Nonempty := ⟨((1,0),0,1,0),by simp [K,Prod.norm_def]⟩
  let R := fun u : (ℝ × ℝ) × Mode => ‖errors k w m u.1 u.2‖ + ‖mass u.2.1‖
  have hr : Continuous R := by
    have hf : Continuous (fun u : (ℝ × ℝ) × Mode => forcing k w u.2.2.1 u.2.2.2) := by
      apply continuous_pi
      intro j
      fin_cases j <;> simp only [forcing,Fin.isValue,Fin.reduceFinMk,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] <;> fun_prop
    have hb := (balance k m).continuous_of_finiteDimensional
    unfold R errors mass
    fun_prop
  have hq : Continuous (fun u : (ℝ × ℝ) × Mode => slack w c i u.2) := by
    unfold slack
    fun_prop
  have pos : ∀ u ∈ K, R u = 0 → 0 < slack w c i u.2 := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩ he
    simp only [mem_sphere_iff_norm, sub_zero] at hp hz
    obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp he
    exact positive_slack hm hw hc i p z (norm_ne_zero_iff.mp (by rw [hp];norm_num))
      (norm_ne_zero_iff.mp (by rw [hz];norm_num)) (norm_eq_zero.mp h₁) (norm_eq_zero.mp h₂)
  obtain ⟨ε,M,hε,hM,h⟩ := Phase.penalty hK hn hq hr (fun _ =>
    add_nonneg (norm_nonneg _) (norm_nonneg _)) pos
  refine ⟨M,hM,?_⟩
  intro ω z ht
  by_cases hz : z = 0
  · subst z
    simp only [Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,norm_zero,add_zero,mul_zero,zero_mul,
      zero_add]
    exact mul_nonneg hM.le (norm_nonneg _)
  let p : ℝ × ℝ := (1, ω)
  have hp : 1 ≤ ‖p‖ := by simp [p,Prod.norm_def]
  have hp' : 0 < ‖p‖ := by linarith
  have hz' := norm_pos_iff.mpr hz
  let y := ‖z‖⁻¹ • z
  let a := ‖p‖⁻¹ • p
  have ha : ‖a‖ = 1 := by simp [a,norm_smul,inv_mul_cancel₀ hp'.ne']
  have hy : ‖y‖ = 1 := by simp [y,norm_smul,inv_mul_cancel₀ hz'.ne']
  have hy' : mass y.1 = 0 := by
    unfold mass at ht ⊢
    simp only [y,Prod.smul_fst,Pi.smul_apply,← smul_add,ht,smul_zero]
  have h₁ := h (a,y) (by simp [K,ha,hy])
  simp only [R,hy',norm_zero,add_zero] at h₁
  have h₂ : errors k w m p z = (‖p‖ * ‖z‖) • errors k w m a y := by
    rw [← errors_scale, show ‖p‖ • a = p from smul_inv_smul₀ hp'.ne' p,
      show ‖z‖ • y = z from smul_inv_smul₀ hz'.ne' z]
  have h₃ : slack w c i z = ‖z‖ * slack w c i y := by
    conv => lhs; rw [← show ‖z‖ • y = z from smul_inv_smul₀ hz'.ne' z]
    simp only [slack,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,norm_smul,
      Real.norm_of_nonneg hz'.le]
    ring
  rw [h₂,norm_smul,Real.norm_of_nonneg (by positivity)]
  unfold slack at h₃ h₁
  linarith only [h₃,mul_le_mul_of_nonneg_left (hε.le.trans h₁) hz'.le,
    mul_le_mul_of_nonneg_right hp (show 0 ≤ M * ‖z‖ * ‖errors k w m a y‖ by positivity)]

end LeanTheory.CRN.Design.Sensor

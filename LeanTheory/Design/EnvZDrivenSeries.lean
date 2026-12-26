/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenFastReturn

/-! # Combining the two residence times -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}

/-- Use the energy estimate on the production side and the complex
estimate on the transfer side. Their common bound involves both residence times. -/
theorem series_bound {f g X Y Z : ℝ}
    (hf : 0 < f) (hg : 0 < g) (hD : 0 ≤ D) (hX : X ≤ D) (hx : 0 ≤ X)
    (hY : Y ≤ 2 * D) (he : (g + f) * Y ≤ 2 * (g * D + f * X))
    (h₁ : Z ≤ f * (Y - X)) (h₂ : Z ≤ g * (Y + D)) :
    (g + f) * Z ≤ 4 * f * g * D := by
  rcases le_total f (3*g) with h|h
  · have hi : (g+f)*(Y-X) ≤ 4*g*D := by
      linarith only [he,mul_le_mul_of_nonneg_right h hx,mul_le_mul_of_nonneg_left hX hg.le]
    linarith only [mul_le_mul_of_nonneg_left h₁ (add_pos hg hf).le,
      mul_le_mul_of_nonneg_left hi hf.le]
  have hi : (g+f)*(Y+D) ≤ 4*f*D := by
    linarith only [mul_le_mul_of_nonneg_left hY (add_pos hg hf).le,
      mul_le_mul_of_nonneg_right h hD]
  linarith only [mul_le_mul_of_nonneg_left h₂ (add_pos hg hf).le,
    mul_le_mul_of_nonneg_left hi hg.le]

/-- No ratio between turnover and transfer is required. -/
theorem BalanceRow.series_stock (q : BalanceRow k m E y (loadRatio k m) γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (ha : k 0 ≤ k 3 + k 4)
    (hp : ∀ x ∈ S, x 3 ≤ E) {V : ℝ} (hv : ∀ x ∈ S, |x 4 - y 4| ≤ V)
    (hW : E * V / y 4 ≤ D) (hX : M 0 ≤ D) (hY : M 3 ≤ 2 * D) :
    loadRatio k m * (k 0 + m) * (M 0 - M 6) ≤ 4 * w * D := by
  have hs := nucleotide_full hk hm hy hS h ha
  have h₂ := hy.2 2
  norm_num [envz_field] at h₂
  have h₀ := (load_eq hk hm hy).2.1
  have hd := add_pos (add_pos (hk 3) (hk 4)) hm
  have hn := (load_eq hk hm hy).1
  have hi : loadRatio k m * (k 1 * y 1) = cycleRate k m * (y 1 + y 2) := by
    rw [cycle_balance hk hm hy,← mul_assoc,h₀]
    apply le_antisymm
    all_goals
      apply le_of_mul_le_mul_right _ hd
      field_simp
      linarith only [congrArg (fun t => k 4 * t) h₂]
  have hu : loadRatio k m * (k 0 + m) * (M 0 - M 6) ≤ cycleRate k m * (M 3 - M 0) := by
    apply le_of_mul_le_mul_left _ (add_pos (hy.1 1) (hy.1 2))
    linarith only [mul_le_mul_of_nonneg_left hs hn.le,congrArg (fun t => t * (M 3 - M 0)) hi,
      mul_nonneg (mul_pos (mul_pos hn hm) (add_pos (hy.1 1) (hy.1 2))).le (h 6).pos]
  let f := cycleRate k m
  let g := donorExit k m (y 4) + m
  have hf : 0 < f := cycle_positive hk hm
  have hg₀ : 0 < donorExit k m (y 4) :=
    div_pos (mul_pos (hk 7) (mul_pos (hk 5) (hy.1 4)))
      (add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 4)) (hk 6)) (hk 7)) hm)
  have hg : 0 < g := add_pos hg₀ hm
  have hD := (h 0).pos.trans hX
  have he := energy_gain hk hm hy hS h hp hv
  dsimp only at he
  rw [mul_comm (k 4) (k 2)] at he
  have he' : (g+f)*M 3 ≤ 2*(g*D+f*M 0) := by
    unfold g f cycleRate donorExit
    unfold donorExit at hg₀
    linarith only [he,mul_le_mul_of_nonneg_left hW hg₀.le,mul_nonneg hm.le hD]
  have hc : k 7 * M 5 ≤ donorExit k m (y 4) * (M 3 + E * V / y 4) :=
    (free_input hk hm hy hS h hp hv).1
  have h₂' : loadRatio k m * (k 0 + m) * (M 0 - M 6) ≤ g * (M 3 + D) := by
    unfold g
    linarith only [return_stock hk hm hy hS h ha,hc,mul_le_mul_of_nonneg_left hW hg₀.le,
      mul_nonneg hm.le (add_nonneg (h 3).pos hD)]
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₃ h₅
  have heq : g * (y 3 + y 5) = k 4 * y 2 := by
    have hj : donorExit k m (y 4) = j * (k 5 * y 4) := by
      apply (div_eq_iff (add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 4)) (hk 6))
        (hk 7)) hm).ne').mpr
      linarith only [congrArg (fun t => t * (k 5 * y 4)) q.je]
    unfold g
    rw [hj]
    linarith only [h₃,h₅,congrArg (fun t => j*t) h₅,congrArg (fun t => t*y 5) q.je]
  have hw : (g+f)*w = f*g := by
    apply mul_right_cancel₀ (mul_pos (hk 4) (hy.1 2)).ne'
    have hF : f * (y 1 + y 2) = k 4 * y 2 := cycle_balance hk hm hy
    linarith only [congrArg (fun t => w*g*t) hF,congrArg (fun t => w*f*t) heq,
      congrArg (fun t => f*g*t) q.flux]
  apply le_of_mul_le_mul_left _ (add_pos hg hf)
  linarith only [series_bound hf hg hD hX (h 0).pos hY he' hu h₂',
    congrArg (fun t => t*D) hw]

end LeanTheory.CRN.Design.Critical.Driven

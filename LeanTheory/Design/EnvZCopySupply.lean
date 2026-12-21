/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCopyCentered

/-! # A linear dilution bound independent of transfer kinetics and regulator total -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center

open Phase Sensor

variable {k : Fin 11 → ℝ} {m E R θ : ℝ}

/-- A single inequality after balancing the two row constraints. -/
def balanced (k : Fin 11 → ℝ) (m E θ : ℝ) :=
  k 8 * E * (1 + θ) * (k 9 + k 10 + m + k 8 * Growth.Y k) <
    (1 - θ) * m * (k 9 + k 10 + m + θ * (k 8 * Growth.Y k))

theorem balance (hk : ∀ i, 0 < k i) (hm : 0 < m) (hθ : 0 ≤ θ) (hu : θ < 1)
    (h : balanced k m E θ) : ∃ t, Test k m E θ t := by
  let L := k 9 + k 10 + m + k 8 * Growth.Y k
  have hs := mul_pos (hk 8) (Growth.Y_pos hk)
  have hK := add_pos (hk 9) (hk 10)
  have hl : m < L := by unfold L; linarith
  have hp := hm.trans hl
  let t := θ + m * (1 - θ) / L
  have ht : θ < t := lt_add_of_pos_right _ (div_pos (mul_pos hm (sub_pos.mpr hu)) hp)
  have he : (t - θ) * L = m * (1 - θ) := by
    unfold t
    rw [add_sub_cancel_left,div_mul_cancel₀ _ hp.ne']
  have ht' : t ≤ 1 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [he,mul_lt_mul_of_pos_right hl (sub_pos.mpr hu)]
  refine ⟨t,hθ,hu,hθ.trans_lt ht,ht',ht.le,?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ hp.le
    unfold balanced at h
    unfold L at *
    linarith only [h,congrArg (fun x => (1 - θ) * (k 8 * Growth.Y k) * x) he]
  · apply lt_of_mul_lt_mul_right _ hp.le
    unfold balanced at h
    unfold L at *
    linarith only [h,congrArg (fun x => (1 - θ) * (k 9 + k 10 + m) * x) he]

theorem balanced_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (y : State) (hy : Growth.PositiveSteady k m E R y)
    (ho : y 6 = θ * Growth.Y k) (hu : θ < 1) (h : balanced k m E θ) :
    Global k m E R := by
  have hθ : 0 < θ := pos_of_mul_pos_left (ho ▸ hy.1 6) (Growth.Y_pos hk).le
  obtain ⟨t,c⟩ := balance hk hm hθ.le hu h
  exact global_of_attractor hk hm hE hR y hy
    (attract hk c y hy (equilibrium_totals hm y hy.2) ho)

/-- The ATP-bound fraction caps the supply of phosphate independently of transfer. -/
def supply (k : Fin 11 → ℝ) := k 2 * k 4 / (k 2 + k 3 + k 4)

theorem supply_bound (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (y : State) (hy : Growth.PositiveSteady k m E R y) :
    m * y 6 < supply k * E := by
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₆ := hy.2 6
  have h₇ := hy.2 7
  norm_num [envz_field] at h₂ h₃ h₅ h₆ h₇
  have h : m * y 6 < k 4 * y 2 := by
    linarith only [h₃,h₅,h₆,h₇,mul_pos hm (hy.1 3),mul_pos hm (hy.1 5),
      mul_pos hm (hy.1 7),mul_pos (hk 10) (hy.1 7)]
  apply h.trans
  have hp : y 1 + y 2 ≤ E := by linarith only [he,hy.1 0,hy.1 3,hy.1 5,hy.1 7]
  rw [supply,div_mul_eq_mul_div,lt_div_iff₀ (add_pos (add_pos (hk 2) (hk 3)) (hk 4))]
  have ha : y 2 * (k 2 + k 3 + k 4) < k 2 * E := by
    linarith only [h₂,mul_pos hm (hy.1 2),mul_le_mul_of_nonneg_left hp (hk 2).le]
  linarith only [mul_lt_mul_of_pos_left ha (hk 4)]


def gain (k : Fin 11 → ℝ) := max 2 (1 + k 8 * Growth.Y k / (k 9 + k 10))

theorem gain_bound (hk : ∀ i, 0 < k i) (hm : 0 < m) (hθ : 0 ≤ θ) (hu : θ < 1) :
    (1 + θ) * (k 9 + k 10 + m + k 8 * Growth.Y k) ≤
      gain k * (k 9 + k 10 + m + θ * (k 8 * Growth.Y k)) := by
  have hp := add_pos (hk 9) (hk 10)
  have hs := mul_pos (hk 8) (Growth.Y_pos hk)
  have h₀ : 2 ≤ gain k := le_max_left _ _
  have h₁ : k 8 * Growth.Y k / (k 9 + k 10) ≤ gain k - 1 := by
    linarith only [show 1 + k 8 * Growth.Y k / (k 9 + k 10) ≤ gain k from le_max_right _ _]
  rw [div_le_iff₀ hp] at h₁
  have h₂ : k 9 + k 10 + m + k 8 * Growth.Y k ≤ gain k * (k 9 + k 10 + m) := by
    linarith only [h₁,hm,mul_le_mul_of_nonneg_right h₀ hm.le]
  linarith only [mul_le_mul_of_nonneg_left h₂ (sub_pos.mpr hu).le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀
      (add_pos (add_pos hp hm) hs).le) hθ]

/-- Growth per unit of sensor sufficient at any regulator total. -/
def slope (k : Fin 11 → ℝ) := supply k / Growth.Y k + k 8 * gain k

theorem linear_global (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R)
    (hb : slope k * E ≤ m) : Global k m E R := by
  have hs := Growth.Y_pos hk
  have hg : 0 < gain k := lt_max_of_lt_left (by norm_num)
  have hf : 0 < supply k := div_pos (mul_pos (hk 2) (hk 4))
    (add_pos (add_pos (hk 2) (hk 3)) (hk 4))
  unfold slope at hb
  have hm := lt_of_lt_of_le (mul_pos (add_pos (div_pos hf hs) (mul_pos (hk 8) hg)) hE) hb
  obtain ⟨y,hy⟩ := Growth.equilibrium_exists hk hm hE hR
  let θ := y 6 / Growth.Y k
  have ho : y 6 = θ * Growth.Y k := (div_mul_cancel₀ _ hs.ne').symm
  have hθ : 0 < θ := div_pos (hy.1 6) hs
  have h : m * θ < supply k / Growth.Y k * E := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hs,mul_assoc,← ho]
    exact supply_bound hk hm y hy
  have hl : k 8 * E * gain k < (1 - θ) * m := by linarith only [h,hb]
  have hu : θ < 1 := sub_pos.mp (pos_of_mul_pos_left
    ((mul_pos (mul_pos (hk 8) hE) hg).trans hl) hm.le)
  apply balanced_global hk hm hE hR y hy ho hu
  have hp := add_pos (add_pos (add_pos (hk 9) (hk 10)) hm)
    (mul_pos hθ (mul_pos (hk 8) hs))
  unfold balanced
  linarith only [mul_le_mul_of_nonneg_left (gain_bound hk hm hθ.le hu)
    (mul_pos (hk 8) hE).le,mul_lt_mul_of_pos_right hl hp]

/-- The same half-plane works for every choice of transfer association,
dissociation and catalytic release. -/
theorem uniform_transfer (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R)
    (hb : slope k * E ≤ m) (b I J : ℝ) (h₅ : 0 < b) (h₆ : 0 < I) (h₇ : 0 < J) :
    Global ![k 0, k 1, k 2, k 3, k 4, b, I, J, k 8, k 9, k 10] m E R := by
  refine linear_global ?_ hE hR ?_
  case refine_2 => exact hb
  intro i
  fin_cases i <;> norm_num <;> first | assumption | apply hk

theorem normalized (hE : 0 < E) (hR : 0 < R) (hb : 7 * E ≤ 3 * m)
    (b I J : ℝ) (h₅ : 0 < b) (h₆ : 0 < I) (h₇ : 0 < J) :
    Global ![1, 1, 1, 1, 1, b, I, J, 1, 1, 1] m E R := by
  apply uniform_transfer (k := fun _ => 1) (fun _ => zero_lt_one) hE hR _ b I J h₅ h₆ h₇
  norm_num [slope,supply,gain,Growth.Y,envzACRValue,max_def]
  linarith

end LeanTheory.CRN.Design.Critical.Copy.Center

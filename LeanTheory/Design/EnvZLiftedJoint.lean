/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedAbundance

/-! # A joint maximum for the sensor and removal complex -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center

open Phase Sensor Set Real

variable {k : Fin 11 → ℝ} {m E R : ℝ} {θ U : ℝ} {y : State}

def cap (c θ u h : ℝ) := u + c * max 0 (h - θ * u)

theorem cap_line {c a : ℝ} (_hc : 0 ≤ c) (ha : 0 ≤ a) (hac : a ≤ c) (u h : ℝ) :
    (1 - a * θ) * u + a * h ≤ cap c θ u h := by
  unfold cap
  linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (h - θ * u)) ha,
    mul_le_mul_of_nonneg_right hac (le_max_left 0 (h - θ * u))]

theorem cap_mono {c u v h : ℝ} (hc : 0 ≤ c) (ht : c * θ ≤ 1) (hu : u ≤ v) :
    cap c θ u h ≤ cap c θ v h := by
  rcases le_total (h - θ * u) 0 with hl|hl
  · simpa [cap,max_eq_left hl] using hu.trans
      (show v ≤ cap c θ v h from le_add_of_nonneg_right (mul_nonneg hc (le_max_left _ _)))
  have hx := cap_line (θ := θ) hc hc le_rfl v h
  unfold cap at *
  rw [max_eq_right hl]
  linarith only [hx,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht)]

theorem signed_bound (hk : ∀ i, 0 < k i) (hθ : 0 ≤ θ) (ht : θ ≤ 1)
    {g v : ℝ} (hg : 0 ≤ g) (hv : 0 ≤ v) (X : Rows)
    (h : ∀ j, X j ≤ U) (i : Row) (hi : X i = U)
    {d : ℝ} (hd : 0 ≤ d) (hh : X 4 ≤ θ * U + d) (hu : 0 ≤ U) :
    field k θ g v X i ≤ k 8 * Growth.Y k * d := by
  have hn (j : Row) (a : ℝ) (ha : 0 ≤ a) := mul_nonpos_of_nonneg_of_nonpos ha
    (sub_nonpos.mpr (h j))
  have hs := mul_pos (hk 8) (Growth.Y_pos hk)
  have hp := mul_nonneg hs.le hd
  fin_cases i <;> norm_num at hi <;> norm_num [field,hi]
  · linarith only [hp,hn 5 _ (hk 7).le]
  · linarith only [hp,hn 2 _ (hk 1).le,hn 3 _ (mul_pos (hk 2) (coeff hk).2.1).le,
      hn 0 _ (mul_pos (hk 1) (coeff hk).1).le]
  · linarith only [hn 1 _ (hk 0).le,mul_le_mul_of_nonneg_left hh hs.le]
  · linarith only [hp,hn 1 _ (add_pos (hk 3) (hk 4)).le]
  · have he : θ * X 2 ≤ U := (mul_le_mul_of_nonneg_left (h 2) hθ).trans
      (mul_le_of_le_one_left hu ht)
    linarith only [hp,mul_le_mul_of_nonneg_left he (add_pos (hk 9) (hk 10)).le]
  · linarith only [hp,hn 3 _ hg,hn 4 _ hv,hn 0 _ (hk 6).le]

theorem joint_forcing (hk : ∀ i, 0 < k i) (hθ : 0 ≤ θ) (ht : 2 * θ ≤ 1)
    (hb : 2 * θ ≤ β k) (x : State) (hu : 0 ≤ U)
    (h : ∀ j, |row k θ x j| ≤ U) :
    |β k * x 6| ≤ 4 * β k * U + 2 * max 0 (|row k θ x 4| - θ * U) := by
  have hp := (coeff hk).2.2.1
  have hb' : β k ≤ 1 := by
    unfold β
    rw [div_le_iff₀ (add_pos (hk 9) (hk 10))]
    linarith only [hk 9]
  have hz := output k θ x
  have ha := congrArg abs hz
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 1 - θ by linarith only [ht])] at ha
  have hx := ha.le.trans ((abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _))
  rw [abs_mul (β k) (row k θ x 0),abs_mul θ,abs_mul (1 - β k),abs_of_pos hp,abs_of_nonneg hθ,
    abs_of_nonneg (sub_nonneg.mpr hb')] at hx
  linarith only [hx,mul_le_mul_of_nonneg_right ht (abs_nonneg (β k * x 6)),
    mul_le_mul_of_nonneg_left (h 0) hp.le,mul_le_mul_of_nonneg_left (h 2) hθ,
    mul_le_mul_of_nonneg_right hb hu,mul_nonneg hp.le (abs_nonneg (row k θ x 4)),
    le_max_right 0 (|row k θ x 4| - θ * U)]


/-- The active linear functional has strictly negative derivative. -/
theorem joint_strict {c a K s b u l z d F H : ℝ}
    (hc : 1 ≤ c) (ha : 0 ≤ a) (hac : a ≤ c) (ht : c * θ ≤ 1) (hθ : 0 ≤ θ)
    (hu : 0 < U) (hd : 0 ≤ d) (he : a * d = c * d)
    (hs : 0 ≤ s) (hk : 2 * s ≤ c * K) (hb : 0 ≤ b) (hi : 8 * b ≤ K)
    (hz : 0 ≤ z) (hbound : z ≤ u * U + 2 * b * d)
    (hl : (1 + c) * u < l) (hl' : 0 ≤ l)
    (hf : F ≤ s * d + z) (hh : a * H ≤ a * (z - K * d)) :
    (1 - a * θ) * F + a * H < l * (U + c * d) := by
  have hc' : 0 ≤ c := by linarith only [hc]
  have h₁ : 0 ≤ 1 - a * θ := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right hac hθ).trans ht)
  have h₂ : (1 - a * θ) * F ≤ s * d + z :=
    (mul_le_mul_of_nonneg_left hf h₁).trans (mul_le_of_le_one_left
      (add_nonneg (mul_nonneg hs hd) hz) (sub_le_self _ (mul_nonneg ha hθ)))
  have h₃ : s + (1 + c) * (2 * b) ≤ c * K := by
    linarith only [hk,mul_le_mul_of_nonneg_left hi hc',mul_le_mul_of_nonneg_right hc hb]
  linarith only [h₂,hh,congrArg (fun v => K * v) he,mul_le_mul_of_nonneg_right hac hz,
    mul_le_mul_of_nonneg_right h₃ hd,mul_le_mul_of_nonneg_left hbound (add_nonneg zero_le_one hc'),
    mul_lt_mul_of_pos_right hl hu,mul_nonneg hl' (mul_nonneg hc' hd)]

theorem sign_choice (r : ℝ) : ∃ s : ℝ, |s| = 1 ∧ s * r = |r| := by
  rcases le_total 0 r with h|h
  · exact ⟨1,by simp,by simp [abs_of_nonneg h]⟩
  exact ⟨-1,by simp,by simp [abs_of_nonpos h]⟩

theorem scale_field (k : Fin 11 → ℝ) (θ g v s : ℝ) (X : Rows) (i : Row) :
    field k θ g v (fun j => s * X j) i = s * field k θ g v X i := by
  fin_cases i <;> norm_num [field] <;> ring

theorem sign_le {s : ℝ} (hs : |s| = 1) (r : ℝ) : s * r ≤ |r| := by
  exact (le_abs_self _).trans_eq (by rw [abs_mul,hs,one_mul])

theorem active {c h : ℝ} (hc : 0 ≤ c) (θ U : ℝ) :
    ∃ a, 0 ≤ a ∧ a ≤ c ∧ a * max 0 (h - θ * U) = c * max 0 (h - θ * U) ∧
      a * (h - θ * U) = c * max 0 (h - θ * U) := by
  rcases le_total 0 (h - θ * U) with hl|hl
  · exact ⟨c,hc,le_rfl,rfl,by rw [max_eq_right hl]⟩
  exact ⟨0,le_rfl,hc,by simp [max_eq_left hl],by simp [max_eq_left hl]⟩

end LeanTheory.CRN.Design.Critical.Copy.Center

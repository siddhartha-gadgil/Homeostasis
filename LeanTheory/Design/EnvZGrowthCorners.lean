/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZGrowthLinear

/-! # Interpolation of the corrected fifth determinant -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Growth.Jacobian

/-- A correction affine in the linear coefficient leaves the curvature unchanged. -/
def corrected (a b c d r s e f : ℝ) :=
  2 * (hurwitz6Δ₅ a b c d e f - r * hurwitz6Δ₃ a b c d e) - s

private theorem chord {l x h : ℝ} {p : ℝ → ℝ} (hl : l ≤ x) (hh : x ≤ h)
    (hp : 0 < p l) (hq : 0 < p h)
    (hi : (h - x) * p l + (x - l) * p h ≤ (h - l) * p x) : 0 < p x := by
  rcases hl.eq_or_lt with he|he
  · exact he ▸ hp
  have ht := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hh) hp.le)
    (mul_pos (sub_pos.mpr he) hq)
  exact pos_of_mul_pos_right (ht.trans_le hi) (sub_nonneg.mpr (hl.trans hh))

private theorem along_constant {a b c d r s e f l h : ℝ} (ha : 0 < a)
    (hl : l ≤ f) (hh : f ≤ h)
    (hp : 0 < corrected a b c d r s e l) (hq : 0 < corrected a b c d r s e h) :
    0 < corrected a b c d r s e f := by
  apply chord hl hh hp hq
  have hi : 0 ≤ 2 * a ^ 3 * (f - l) * (h - f) * (h - l) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hl))
      (sub_nonneg.mpr hh)) (sub_nonneg.mpr (hl.trans hh))
  unfold corrected hurwitz6Δ₅
  linarith only [hi]

private theorem along_linear {a b c d r s e f l h : ℝ}
    (hl : l ≤ e) (hh : e ≤ h) (hk : 0 ≤ b * (a * b - c) - 2 * a * d + l + e + h)
    (hp : 0 < corrected a b c d r s l f) (hq : 0 < corrected a b c d r s h f) :
    0 < corrected a b c d r s e f := by
  apply chord (p := fun x => corrected a b c d r s x f) hl hh hp hq
  have hi := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh))
    (sub_nonneg.mpr (hl.trans hh))) hk
  unfold corrected hurwitz6Δ₅ hurwitz6Δ₃
  linarith only [hi]

/-- Positivity at four corners implies positivity of the fifth determinant
at the physical coefficients. The third sign is only needed at that point. -/
theorem fifth_corners {a b c d r s e f l h i j : ℝ}
    (ha : 0 < a) (hb : 2 * c ≤ a * b) (hu : 0 < hurwitz6Δ₂ a b c)
    (hv : 0 < hurwitz6Δ₃ a b c d e)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h₀ : 0 ≤ l)
    (hl : l ≤ e) (hh : e ≤ h) (hi : i ≤ f) (hj : f ≤ j)
    (hc : ∀ x ∈ ({l,h} : Set ℝ), ∀ y ∈ ({i,j} : Set ℝ), 0 < corrected a b c d r s x y) :
    0 < hurwitz6Δ₅ a b c d e f := by
  have hk : 0 ≤ b * (a * b - c) - 2 * a * d + l + e + h := by
    apply nonneg_of_mul_nonneg_right _ ha
    have ht := mul_le_mul_of_nonneg_right hb hu.le
    unfold hurwitz6Δ₂ at ht
    unfold hurwitz6Δ₃ at hv
    linarith only [ht,hv,mul_nonneg ha.le h₀,mul_le_mul_of_nonneg_left hh ha.le]
  have ht (x : ℝ) (hx : x ∈ ({l,h} : Set ℝ)) :=
    along_constant ha hi hj (hc x hx i (by simp)) (hc x hx j (by simp))
  have hv' := along_linear hl hh hk (ht l (by simp)) (ht h (by simp))
  unfold corrected at hv'
  linarith only [hv',hs,mul_nonneg hr hv.le]


private theorem twice_shift (a : Fin 7 → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (h₀ : a 0 = 1) (ha : 0 < a 1) (hc : 0 < a 3)
    (hb : 2 * a 2 ≤ (a 1) ^ 2) (ht : 3 * a 3 ≤ a 1 * a 2) :
    2 * shift a m 3 ≤ shift a m 1 * shift a m 2 := by
  simp [shift,h₀]
  linarith only [hc,ht,mul_le_mul_of_nonneg_left hb hm,
    show 0 ≤ 4 * m * (a 1) ^ 2 + 25 * m ^ 2 * a 1 + 50 * m ^ 3 by positivity]

/-- A lower bound on the second determinant supplying the cubic chord estimate. -/
theorem twice_third_coeff {A B C D F G H I J L M N O m : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hF : 0 < F)
    (hG : 0 < G) (hH : 0 < H) (hI : 0 < I) (hJ : 0 < J)
    (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hO : 0 < O) (hm : 0 ≤ m) :
    let a := shift (raw A B C D F G H I J L M N O) m
    2 * a 3 ≤ a 1 * a 2 := by
  apply twice_shift _ hm rfl _ _ _
    (unshifted_third hA hB hC hD hF hG hH hI hJ hL hM hN hO).2.1
  · simp only [raw,Fin.isValue,Matrix.cons_val]
    positivity
  · simp only [raw,Fin.isValue,Matrix.cons_val]
    positivity
  · simp only [raw,Fin.isValue,Matrix.cons_val]
    linarith only [show 0 ≤ A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 + F ^ 2 + G ^ 2 + H ^ 2 +
      I ^ 2 + J ^ 2 + L ^ 2 + M ^ 2 + N ^ 2 + O ^ 2 +
      2 * (G * H + G * I + H * I + I * J + B * C + A * B + C * D + D * F + A * L +
        N * O + M * N + L * (N + O + M)) by positivity]

/-- Four sign tests involving only rate variables and growth.
The expressions are defined off equilibrium as well. -/
def cornerTests (A B C D F G H I J L M N O m : ℝ) : Prop :=
  let a := shift (raw A B C D F G H I J L M N O) m
  let U := D + F + m
  let W := (A + m) * (N + O + m) + m * L
  let V := G * (J + m) + m * (I + J + m)
  let Z := G + I + J
  let K := A * C * F * G * J * M * L ^ 2 * ((F + Z) * ((B + C) ^ 3 + A * B ^ 2 + L * (B + C) ^ 2) +
    C * L * (D * F + F ^ 2 + F * (G + J) + (G + I) * Z + J * (I + J)))
  let r := (C * F * (G + H + I + J) + J * G * (C + D + F)) *
    (B * U * L * V * (M + m) - A * C * F * G * J * M)
  let s := 2 * K * (C * W - B * L * O) + G * J * L ^ 2 *
    (C * F * G + C * F * J + C * G * J + F * G * J) *
    (A * N + A * O + 2 * L * m + M * O) * (A * M * O - C * F * L) ^ 2
  let e := a 5 + H * J * B * L * O
  let f := a 6 + H * J * B * U * L * O
  ∀ x ∈ ({e - H * J * C * W,e} : Set ℝ), ∀ y ∈ ({f - H * J * C * F * W,f} : Set ℝ),
    0 < corrected (a 1) (a 2) (a 3) (a 4) r s x y

/-- At a positive steady state the two balance inequalities enclose the
physical coefficients, and the third bounds the transfer correction. -/
theorem of_corners {k : Fin 11 → ℝ} {m E R : ℝ} {x : Fin 8 → ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : PositiveSteady k m E R x)
    (ht : cornerTests (k 0) (k 1) (k 2) (k 3) (k 4) (k 5 * x 4) (k 5 * x 3)
      (k 6) (k 7) (k 8 * x 6) (k 8 * x 0) (k 9) (k 10) m) : IsHurwitz (block k m x) := by
  apply of_fifth hk hm hx
  have ha := first_positive hk hm hx
  have hu := second_positive hk hm hx.1
  have hv := third_positive hk hm hx.1
  dsimp only at hu hv ⊢
  have h1 := block_coeff k m x 1
  rw [show 6 - (1 : Fin 7).val = 5 by rfl] at h1
  have h2 := block_coeff k m x 2
  rw [show 6 - (2 : Fin 7).val = 4 by rfl] at h2
  have h3 := block_coeff k m x 3
  rw [show 6 - (3 : Fin 7).val = 3 by rfl] at h3
  have h4 := block_coeff k m x 4
  rw [show 6 - (4 : Fin 7).val = 2 by rfl] at h4
  have h5 := block_coeff k m x 5
  rw [show 6 - (5 : Fin 7).val = 1 by rfl] at h5
  have h6 := block_coeff k m x 6
  rw [show 6 - (6 : Fin 7).val = 0 by rfl] at h6
  rw [h1] at ha
  rw [h1,h2,h3] at hu
  rw [h1,h2,h3,h4,h5] at hv
  rw [h1,h2,h3,h4,h5,h6]
  have hA := hk 0
  have hB := hk 1
  have hC := hk 2
  have hD := hk 3
  have hF := hk 4
  have hG := mul_pos (hk 5) (hx.1 4)
  have hH := mul_pos (hk 5) (hx.1 3)
  have hI := hk 6
  have hJ := hk 7
  have hL := mul_pos (hk 8) (hx.1 6)
  have hM := mul_pos (hk 8) (hx.1 0)
  have hN := hk 9
  have hO := hk 10
  obtain ⟨_,he,hf,hg⟩ := equilibrium_bounds hk hm hx
  have hb := twice_third_coeff hA hB hC hD hF hG hH hI hJ hL hM hN hO hm
  have hl := shift_linear_lower hA hB hC hD hF hG hH hI hJ hL hM hN hO hm
  unfold cornerTests at ht
  dsimp only at ht
  refine fifth_corners ha hb hu hv ?_ ?_ hl.le ?_ ?_ ?_ ?_ ht
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr hg)
  · have hd := sub_nonneg.mpr he
    positivity
  · apply sub_le_iff_le_add.mpr
    exact add_le_add le_rfl (by linarith only [mul_le_mul_of_nonneg_left he (mul_pos hH hJ).le])
  · exact le_add_of_nonneg_right (by positivity)
  · apply sub_le_iff_le_add.mpr
    exact add_le_add le_rfl (by linarith only [mul_le_mul_of_nonneg_left hf (mul_pos hH hJ).le])
  · exact le_add_of_nonneg_right (by positivity)

end LeanTheory.CRN.Design.Growth.Jacobian

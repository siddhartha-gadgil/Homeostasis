/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZUniform

/-! # Translating competition and half-life comparisons into the stability hypothesis -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

open Set Phase

/-- Solve the first-step equation for repeated ATP encounters before
the first ADP capture, using the closed kinetic rates. -/
theorem competition_odds (k : Fin 11 → ℝ) (hk : ∀ i, 0 < k i) (q : ℝ)
    (hq : q = k 2 / (k 1 + k 2) * (k 4 / (k 3 + k 4) + k 3 / (k 3 + k 4) * q)) :
    q = ratio k / (1 + ratio k) := by
  have h₁ := hk 1
  have h₂ := hk 2
  have h₃ := hk 3
  have h₄ := hk 4
  unfold ratio
  field_simp at hq ⊢
  linarith only [hq]

/-- In the closed model halving total phosphorylated regulator by time
s implies a lower bound on the catalytic rate of phosphate removal.
The assay and the application must share that rate. -/
theorem half_life (k : Fin 11 → ℝ) (hk : ∀ i, 0 < k i) (E R s : ℝ)
    (y : ℝ → Fin 8 → ℝ) (hs : 0 < s)
    (hn : ∀ t ∈ Icc 0 s, 0 ≤ y t)
    (hd : ∀ t ∈ Icc 0 s, HasDerivAt y (velocity k 0 E R (y t)) t)
    (hp : 0 < y 0 6 + y 0 7) (hh : 2 * (y s 6 + y s 7) ≤ y 0 6 + y 0 7) :
    Real.log 2 ≤ k 10 * s := by
  let P := fun t => y t 6 + y t 7
  let g := fun t => Real.exp (k 10 * t) * P t
  let d := fun t => Real.exp (k 10 * t) * (k 7 * y t 5 + k 10 * y t 6)
  have der (t) (ht : t ∈ Icc 0 s) : HasDerivAt g (d t) t := by
    have hv := hasDerivAt_pi.mp (hd t ht)
    convert (((hasDerivAt_id' t).const_mul (k 10)).exp).mul ((hv 6).add (hv 7)) using 1
    norm_num [d,velocity,envz_field]
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g d hs
    (fun t h => (der t h).continuousAt.continuousWithinAt)
    (fun t h => der t (Ioo_subset_Icc_self h))
  have h := hn t (Ioo_subset_Icc_self ht)
  have h₀ : 0 ≤ d t := mul_nonneg (Real.exp_pos _).le
    (add_nonneg (mul_nonneg (hk 7).le (h 5)) (mul_nonneg (hk 10).le (h 6)))
  rw [he,sub_zero] at h₀
  have hle := sub_nonneg.mp (show 0 ≤ g s - g 0 by simpa using (le_div_iff₀ hs).mp h₀)
  simp only [g,P,mul_zero,Real.exp_zero,one_mul] at hle
  apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mpr
  apply le_of_mul_le_mul_right _ hp
  linarith only [hle,mul_le_mul_of_nonneg_left hh (Real.exp_pos (k 10 * s)).le]


/-- The closed competition probability and either of two comparisons
of the removal exit rate with dilution imply the stability test. -/
theorem kinetic_pairs (k : Fin 11 → ℝ) (hk : ∀ i, 0 < k i) (m q : ℝ)
    (hq : q = ratio k / (1 + ratio k))
    (h : (q ≤ 1 / 2 ∧ 45 * m ≤ k 9 + k 10) ∨
      (q ≤ 1 / 3 ∧ 90 / 7 * m ≤ k 9 + k 10) ∨ (q ≤ 6 / 11 ∧ m = 0)) :
    ratio k + 9 * (m / (k 9 + k 10)) ≤ 6 / 5 := by
  have hr : 0 < ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have hp : 0 < 1 + ratio k := by positivity
  have hK := add_pos (hk 9) (hk 10)
  have he := (div_eq_iff hp.ne').mp hq.symm
  rcases h with ⟨hq',hh⟩|⟨hq',hh⟩|⟨hq',hh⟩
  · have hd : m / (k 9 + k 10) ≤ 1 / 45 := (div_le_iff₀ hK).mpr (by linarith)
    linarith only [hd,he,mul_le_mul_of_nonneg_right hq' hp.le]
  · have hd : m / (k 9 + k 10) ≤ 7 / 90 := (div_le_iff₀ hK).mpr (by linarith)
    linarith only [hd,he,mul_le_mul_of_nonneg_right hq' hp.le]
  · rw [hh,zero_div]
    linarith only [he,mul_le_mul_of_nonneg_right hq' hp.le]

/-- Sufficient time comparisons when the assay rate also applies under
growth. The half-life and doubling time must use the same units. -/
theorem time_pairs (k : Fin 11 → ℝ) (hk : ∀ i, 0 < k i) (m q s T : ℝ)
    (hm : 0 ≤ m) (hq : q = ratio k / (1 + ratio k)) (hs : 0 < s)
    (hhalf : Real.log 2 ≤ k 10 * s) (hd : m * T = Real.log 2)
    (h : (q ≤ 1 / 2 ∧ 45 * s ≤ T) ∨ (q ≤ 1 / 3 ∧ 90 / 7 * s ≤ T)) :
    ratio k + 9 * (m / (k 9 + k 10)) ≤ 6 / 5 := by
  have he (c : ℝ) (hc : c * s ≤ T) : c * m ≤ k 9 + k 10 := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [mul_le_mul_of_nonneg_left hc hm,hd,hhalf,mul_pos (hk 9) hs]
  apply kinetic_pairs k hk m q hq
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl ⟨h₁,he _ h₂⟩
  · exact Or.inr (Or.inl ⟨h₁,he _ h₂⟩)

end LeanTheory.CRN.Design.Sensor

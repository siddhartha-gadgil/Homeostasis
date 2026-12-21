/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZReturn
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FinCases

/-! # Equilibrium-weighted column bounds for the sensor chain -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

/-- Positive weights with nonnegative net replacement in every row. -/
structure Weights (k : Chain) (m : ℝ) (w : Fin 6 → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  free : k.A * w 1 + k.D * w 3 + k.J * w 5 ≤ (m + k.B + k.C) * w 0
  adp : k.B * w 0 + k.K * w 2 ≤ (m + k.A + k.H) * w 1
  removal : k.H * w 1 ≤ (m + k.K) * w 2
  atp : k.C * w 0 ≤ (m + k.D + k.F) * w 3
  phospho : k.F * w 3 + k.I * w 5 ≤ (m + k.g) * w 4
  transfer : k.g * w 4 ≤ (m + k.I + k.J) * w 5

variable {k : Chain} {s h p : ℂ} {v : Fin 6 → ℂ} {w : Fin 6 → ℝ}

/-- The weighted maximum is achieved at a driven vertex. A strict deficit
at a vertex propagates to every unforced successor. -/
theorem maximum (hr : 0 ≤ s.re) (hw : Weights k s.re w) (hv : Rows k s v h p)
    (T : ℝ) (hh : h ≠ 0 → ‖v 2‖ ≤ T * w 2)
    (hp : p ≠ 0 → ‖v 4‖ ≤ T * w 4)
    (hn : ‖v 2‖ ≤ T * w 2 ∨ ‖v 4‖ ≤ T * w 4) :
    ∀ i, ‖v i‖ ≤ T * w i := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖ / w i)
    Finset.univ_nonempty
  let M := ‖v j‖ / w j
  have hm : 0 ≤ M := div_nonneg (norm_nonneg _) (hw.pos _).le
  have le (i : Fin 6) : ‖v i‖ ≤ M * w i :=
    (div_le_iff₀ (hw.pos i)).mp (hj i (Finset.mem_univ _))
  suffices M ≤ T from fun i => (le i).trans (mul_le_mul_of_nonneg_right this (hw.pos i).le)
  by_contra! hM
  have bound (i : Fin 6) (a : ℂ) : a.re * ‖v i‖ ≤ ‖a * v i‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (norm_nonneg _)
  have mul (r : ℝ) (hr : 0 < r) (i : Fin 6) : ‖(r : ℂ) * v i‖ = r * ‖v i‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have free := (bound 0 (s + k.B + k.C)).trans (hv.free ▸ le_rfl :
    ‖(s + k.B + k.C) * v 0‖ ≤ ‖(k.A : ℂ) * v 1 + k.D * v 3 + k.J * v 5‖)
  have h₀ := free.trans ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl))
  rw [Complex.add_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,
    mul _ k.hA,mul _ k.hD,mul _ k.hJ] at h₀
  have h₁ := bound 1 (s + k.A + k.H)
  rw [hv.adp] at h₁
  replace h₁ := h₁.trans (norm_add_le _ _)
  rw [Complex.add_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,
    mul _ k.hB,mul _ k.hK] at h₁
  have h₃ := bound 3 (s + k.D + k.F)
  rw [hv.atp,Complex.add_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,
    mul _ k.hC] at h₃
  have h₅ := bound 5 (s + k.I + k.J)
  rw [hv.transfer,Complex.add_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,
    mul _ k.hg] at h₅
  let P := fun i => ‖v i‖ < M * w i
  have lt (i : Fin 6) (hi : ‖v i‖ ≤ T * w i) : P i :=
    hi.trans_lt (mul_lt_mul_of_pos_right hM (hw.pos _))
  have adp (h' : P 0 ∨ P 2) : P 1 := by
    apply lt_of_mul_lt_mul_left _ (add_nonneg (add_nonneg hr k.hA.le) k.hH.le)
    have hb := mul_le_mul_of_nonneg_left (le 0) k.hB.le
    have hk := mul_le_mul_of_nonneg_left (le 2) k.hK.le
    have he := mul_le_mul_of_nonneg_left hw.adp hm
    rcases h' with h | h
    · linarith only [he,h₁,hk,mul_lt_mul_of_pos_left h k.hB]
    · linarith only [he,h₁,hb,mul_lt_mul_of_pos_left h k.hK]
  have removal (h' : P 1) : P 2 := by
    by_cases hh' : h = 0
    · have h₂ := bound 2 (s + k.K)
      rw [hv.removal,hh',add_zero,Complex.add_re,Complex.ofReal_re,mul _ k.hH] at h₂
      apply lt_of_mul_lt_mul_left _ (add_nonneg hr k.hK.le)
      linarith only [h₂,mul_lt_mul_of_pos_left h' k.hH,mul_le_mul_of_nonneg_left hw.removal hm]
    · exact lt _ (hh hh')
  have transfer (h' : P 4) : P 5 := by
    apply lt_of_mul_lt_mul_left _ (add_nonneg (add_nonneg hr k.hI.le) k.hJ.le)
    linarith only [h₅,mul_lt_mul_of_pos_left h' k.hg,mul_le_mul_of_nonneg_left hw.transfer hm]
  have hz : P 0 := by
    apply lt_of_mul_lt_mul_left _ (add_nonneg (add_nonneg hr k.hB.le) k.hC.le)
    have he := mul_le_mul_of_nonneg_left hw.free hm
    have hd := mul_le_mul_of_nonneg_left (le 3) k.hD.le
    by_cases h' : P 2
    · linarith only [h₀,he,hd,mul_lt_mul_of_pos_left (adp (.inr h')) k.hA,
        mul_le_mul_of_nonneg_left (le 5) k.hJ.le]
    · have hp' := hn.resolve_left (fun e => h' (lt _ e))
      linarith only [h₀,he,hd,mul_lt_mul_of_pos_left (transfer (lt _ hp')) k.hJ,
        mul_le_mul_of_nonneg_left (le 1) k.hA.le]
  have ht' : P 3 := by
    apply lt_of_mul_lt_mul_left _ (add_nonneg (add_nonneg hr k.hD.le) k.hF.le)
    linarith only [h₃,mul_lt_mul_of_pos_left hz k.hC,mul_le_mul_of_nonneg_left hw.atp hm]
  have hph : P 4 := by
    by_cases hp' : p = 0
    · have h₄ := bound 4 (s + k.g)
      rw [hv.phospho,hp',add_zero] at h₄
      replace h₄ := h₄.trans (norm_add_le _ _)
      rw [Complex.add_re,Complex.ofReal_re,mul _ k.hF,mul _ k.hI] at h₄
      apply lt_of_mul_lt_mul_left _ (add_nonneg hr k.hg.le)
      linarith only [h₄,mul_lt_mul_of_pos_left ht' k.hF,mul_le_mul_of_nonneg_left hw.phospho hm,
        mul_le_mul_of_nonneg_left (le 5) k.hI.le]
    · exact lt _ (hp hp')
  have ha := adp (.inl hz)
  have all : ∀ i, P i := by
    intro i
    fin_cases i
    · exact hz
    · exact ha
    · exact removal ha
    · exact ht'
    · exact hph
    · exact transfer hph
  have hj' : ‖v j‖ < M * w j := all j
  rw [show M * w j = ‖v j‖ from div_mul_cancel₀ _ (hw.pos j).ne'] at hj'
  exact lt_irrefl _ hj'


/-- The scalar load bounds the driven coordinate and its difference
from the applied input, with the same constant. -/
theorem load_gain {z u x : ℂ} (hr : 0 ≤ s.re) (hi : 0 ≤ s.im) (hs : s ≠ 0)
    (hz : Sector z) (he : (s + z) * x = s * u) :
    ‖x‖ ≤ 1.011 * ‖u‖ ∧ ‖x - u‖ ≤ 1.011 * ‖u‖ := by
  obtain ⟨h₁,h₂⟩ := sector_gain hr hi hz
  have hn : 0 < ‖s + z‖ := by
    by_contra! h
    linarith [norm_pos_iff.mpr hs]
  constructor
  · apply le_of_mul_le_mul_left _ hn
    rw [← norm_mul,he,norm_mul]
    linarith only [mul_le_mul_of_nonneg_right h₁ (norm_nonneg u)]
  · have he' : (s + z) * (x - u) = -(z * u) := by linear_combination he
    apply le_of_mul_le_mul_left _ hn
    rw [← norm_mul,he',norm_neg,norm_mul]
    linarith only [mul_le_mul_of_nonneg_right h₂ (norm_nonneg u)]

/-- Gain for either single sensor input, in equilibrium coordinates. -/
theorem column {u : ℂ} {j : Fin 6}
    (hr : 0 ≤ s.re) (hi : 0 ≤ s.im) (hs : s ≠ 0) (hw : Weights k s.re w)
    (hv : (j = 2 ∧ Rows k s v (s * (w 2 * u)) 0) ∨
          (j = 4 ∧ Rows k s v 0 (s * (w 4 * u)))) :
    ∀ i, ‖v i - (if i = j then (w i : ℂ) * u else 0)‖ ≤ 1.011 * ‖u‖ * w i := by
  have gain (i : Fin 6) (z : ℂ) (hz : Sector z)
      (he : (s + z) * v i = s * (w i * u)) :
      ‖v i‖ ≤ 1.011 * ‖u‖ * w i ∧ ‖v i - (w i : ℂ) * u‖ ≤ 1.011 * ‖u‖ * w i := by
    have hg := load_gain hr hi hs hz he
    rw [norm_mul (w i : ℂ),Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hw.pos i),
      mul_comm (w i),← mul_assoc] at hg
    exact hg
  rcases hv with ⟨rfl,hv⟩ | ⟨rfl,hv⟩
  · obtain ⟨z,hz,he⟩ := removal_load hr hi hv
    have hg := gain 2 z hz he
    intro i
    split
    · subst i
      exact hg.2
    · rw [sub_zero]
      exact maximum hr hw hv _ (fun _ => hg.1) (fun h => (h rfl).elim) (.inl hg.1) i
  · obtain ⟨z,hz,he⟩ := phospho_load hr hi hv
    have hg := gain 4 z hz he
    intro i
    split
    · subst i
      exact hg.2
    · rw [sub_zero]
      exact maximum hr hw hv _ (fun h => (h rfl).elim) (fun _ => hg.1) (.inr hg.1) i

end LeanTheory.CRN.Design.Sensor

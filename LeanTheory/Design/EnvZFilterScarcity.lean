/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFilterGain

/-! # Stability near either abundance axis at arbitrary transfer binding and growth -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Filters

open Phase Sensor Set Filter

variable {k : Fin 11 → ℝ} {m E R H : ℝ} {y : State}

/-- Factor relating total sensor to free donor plus total regulator. -/
def factor (k : Fin 11 → ℝ) (H : ℝ) :=
  1 + (1 + (1 + k 1 / k 0) * ((k 3 + k 4 + H) / k 2)) * ((H + k 7) / k 4)

theorem factor_pos (hk : ∀ i, 0 < k i) (hh : 0 < H) : 0 < factor k H := by
  have h₀ := hk 0
  have h₁ := hk 1
  have h₂ := hk 2
  have h₃ := hk 3
  have h₄ := hk 4
  have h₇ := hk 7
  unfold factor
  positivity

theorem supply (hk : ∀ i, 0 < k i) (hm : 0 < m) (hh : m ≤ H)
    (hy : Growth.PositiveSteady k m E R y) : E ≤ factor k H * (y 3 + R) := by
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have h₀ := hy.2 0
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₂ h₃ h₅ h₇
  have ha : y 0 ≤ k 1 / k 0 * y 1 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (hk 0)]
    linarith only [h₀,h₇,mul_pos hm (hy.1 0),mul_pos hm (hy.1 7)]
  have hz : y 1 ≤ (k 3 + k 4 + H) / k 2 * y 2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (hk 2)]
    linarith only [h₂,mul_le_mul_of_nonneg_right hh (hy.1 2).le]
  have hu := hm.trans_le hh
  have hc : y 5 ≤ R := by linarith only [hr,hy.1 4,hy.1 6,hy.1 7]
  have hp : y 2 ≤ (H + k 7) / k 4 * (y 3 + R) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (hk 4)]
    linarith only [h₃,h₅,mul_le_mul_of_nonneg_right hh (hy.1 3).le,
      mul_le_mul ((add_le_add_left hh (k 7))) hc (hy.1 5).le (add_pos hu (hk 7)).le,
      mul_pos (hk 7) (hy.1 3)]
  have hj := div_pos (hk 1) (hk 0)
  have hd := div_pos (add_pos (add_pos (hk 3) (hk 4)) hu) (hk 2)
  have hq := add_pos zero_lt_one hj
  unfold factor
  linarith only [he,hr,ha,hy.1 4,hy.1 6,mul_le_mul_of_nonneg_left hz hq.le,
    mul_le_mul_of_nonneg_left hp (add_pos zero_lt_one (mul_pos hq hd)).le]

theorem feedback_bound (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) {P : ℝ} (hp : 0 < P) (hl : P ≤ y 3) :
    feedback k m y ≤ k 7 / P * pGain k + k 8 * aGain k := by
  have hL := add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 3)) (hk 6)) (hk 7)) hm
  have hK := add_pos (add_pos (add_pos (mul_pos (hk 8) (hy.1 0)) (hk 9)) (hk 10)) hm
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (gain_pos hk).1.le
    rw [transfer,div_le_div_iff₀ hL hp]
    linarith only [mul_le_mul_of_nonneg_left hl (mul_pos (hk 7) (hk 5)).le,
      mul_pos (hk 7) (add_pos (add_pos (hk 6) (hk 7)) hm)]
  apply mul_le_mul_of_nonneg_right _ (gain_pos hk).2.le
  rw [removal,div_le_iff₀ hK]
  linarith only [mul_pos (hk 8) (add_pos (add_pos (mul_pos (hk 8) (hy.1 0)) (hk 9)) hm)]

/-- A direct abundance test without measuring the equilibrium. -/
theorem regulator_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hh : m ≤ H) {P : ℝ} (hp : 0 < P) (hs : factor k H * (P + R) ≤ E)
    (hc : 4 * ((k 7 / P * pGain k + k 8 * aGain k) * R) < 1) : Global k m E R := by
  obtain ⟨y,hy⟩ := Growth.equilibrium_exists hk hm hE hR
  have hl : P ≤ y 3 := by
    have h := le_of_mul_le_mul_left (hs.trans (supply hk hm hh hy))
      (factor_pos hk (hm.trans_le hh))
    linarith only [h]
  exact filter_global hk hm hE hR hy (lt_of_le_of_lt (by
    gcongr
    exact feedback_bound hk hm hy hp hl) hc)


/-- For a given positive sensor floor, the regulator cutoff is independent
of growth, transfer binding and the sensor concentration above this floor. -/
theorem regulator_floor (hk : ∀ i, 0 < k i) {a : ℝ} (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ ∀ b E R m : ℝ, 0 < b → a ≤ E → 0 < R → R < r → 0 < m →
      Global (Function.update k 5 b) m E R := by
  have hH : 0 < cutoff k :=
    lt_max_of_lt_left (lt_max_of_lt_left (hk 1))
  have hf := factor_pos hk hH
  let P := a / factor k (cutoff k) / 2
  have hp : 0 < P := by unfold P; positivity
  let C := k 7 / P * pGain k + k 8 * aGain k
  have hc : 0 < C := add_pos (mul_pos (div_pos (hk 7) hp) (gain_pos hk).1)
    (mul_pos (hk 8) (gain_pos hk).2)
  refine ⟨min P (1 / (4 * C)),by positivity,?_⟩
  intro b E R m hb hE hR hr hm
  have hj := Copy.Center.rebind hk hb
  rcases lt_or_ge (cutoff k) m with hh|hh
  · exact rapid hj (ha.trans_le hE) hR hh
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hr
  rw [lt_div_iff₀ (by positivity)] at hr₂
  have hs : factor k (cutoff k) * (P + R) ≤ E := by
    apply le_trans _ hE
    rw [mul_comm,← le_div_iff₀ hf]
    change P + R ≤ _
    unfold P at *
    linarith only [hr₁]
  have ht : 4 * (C * R) < 1 := by linarith only [hr₂]
  exact regulator_test hj hm (ha.trans_le hE) hR hh hp hs ht

/-- A common neighborhood of both abundance axes. Fix every kinetic
constant except transfer association. Neither the larger total nor the
dilution rate needs a bound. -/
theorem either_axis (hk : ∀ i, 0 < k i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ b E R m : ℝ, 0 < b → 0 < E → 0 < R → min E R < ρ →
      0 < m → Global (Function.update k 5 b) m E R := by
  obtain ⟨a,ha,h⟩ := Copy.Center.all_growth hk
  obtain ⟨r,hr,h'⟩ := regulator_floor hk ha
  refine ⟨min a r,lt_min ha hr,?_⟩
  intro b E R m hb hE hR hs hm
  rcases lt_or_ge E a with he|he
  · exact h b E R m hb hE he hR hm
  have hu := lt_min_iff.mp hs
  have hl := (min_lt_iff.mp hu.1).resolve_left he.not_gt
  rw [min_eq_right (hl.le.trans he)] at hs
  exact h' b E R m hb he hR (lt_min_iff.mp hs).2 hm

end LeanTheory.CRN.Design.Critical.Filters

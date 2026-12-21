/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCopyTrap

/-! # A single near-threshold stability region for all transfer binding rates -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy

open Phase Sensor

variable {k : Fin 11 → ℝ}

theorem narrow (hk : ∀ i, 0 < k i) :
    ∃ B : ℝ, 0 < B ∧ ∀ E : ℝ, E ≤ B → margin k E B (fraction k) := by
  obtain ⟨ha,_,hb,hkβ⟩ := coeff hk
  let q := fraction k
  have hq : 0 < q := (budget hk).pos
  have hi := hk 6
  have hc : 0 < cost k 1 1 := by
    unfold cost
    exact mul_pos hkβ (by positivity)
  let B := q ^ 8 * (k 6 * q ^ 8) / ((2 * q ^ 8 + 1) * cost k 1 1) / 2
  have hp : 0 < B := by unfold B; positivity
  refine ⟨B,hp,?_⟩
  intro E he
  have he' : cost k E B ≤ B * cost k 1 1 := by
    unfold cost
    linarith only [mul_le_mul_of_nonneg_left he
      (mul_pos hkβ (show 0 < 2 + 1 / β k by positivity)).le]
  have hl : B < q ^ 8 * (k 6 * q ^ 8) / ((2 * q ^ 8 + 1) * cost k 1 1) := by
    unfold B at *
    linarith only [hp]
  rw [lt_div_iff₀ (by positivity)] at hl
  change (2 * q ^ 8 + 1) * cost k E B < _
  exact (mul_le_mul_of_nonneg_left he' (by positivity)).trans_lt (by linarith only [hl])

/-- Choose all three scales before choosing transfer association, total regulator
or growth. For zero growth the positive class condition remains necessary. -/
theorem uniform_binding (hk : ∀ i, 0 < k i) :
    ∃ ρ δ σ : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < σ ∧
      ∀ b E R m : ℝ, 0 < b → 0 < E → E < ρ → 0 < R → Growth.Y k - δ ≤ R →
        0 ≤ m → m < σ * E → (m = 0 → Growth.Y k < R) →
        Cut.ClassGlobal (Function.update k 5 b) m E R := by
  obtain ⟨B,hB,hc⟩ := narrow hk
  have hs := Growth.Y_pos hk
  have ha := hk 0
  have hd := hk 8
  have hb := (coeff hk).2.2.1
  have hf := Cut.factor_pos hk
  let L := k 8 * (B / 4)
  have hl : 0 < L := by unfold L; positivity
  let w := passage hk hl
  obtain ⟨wa,wt,wp,wc,wh⟩ := w.pos
  have hn : 0 < w.N := by unfold Passage.N; positivity
  have hw : 0 < w.M := by unfold Passage.M; positivity
  let ε := k 8 * β k * (B / 2) / w.N
  have he : 0 < ε := by unfold ε; positivity
  let D := B + Growth.Y k + ε * B * w.a
  have hp : 0 < D := by unfold D; positivity
  let r := Cut.limit k (Cut.fraction k (2 * Growth.Y k))
  have hr : 0 < r := (Cut.feedback hk
    (Cut.budget hk (show 0 < 2 * Growth.Y k by positivity)).pos).2.1
  refine ⟨min (min B (B / 2 / (Cut.factor k + ε * w.M)))
    (min (Growth.Y k / Cut.factor k) (r / k 8)), B / 4, ε / D,
    by positivity, by positivity, by positivity, ?_⟩
  intro b E R m hpos hE hu hR hreg hm hg hzero
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
  obtain ⟨hEB,hsmall⟩ := lt_min_iff.mp h₁
  let j := Function.update k 5 b
  have hj : ∀ i, 0 < j i := by
    intro i
    by_cases h : i = 5
    · simpa [j,h] using hpos
    simpa [j,h] using hk i
  have h5 : j 5 = b := Function.update_self _ _ _
  rcases le_total b (k 8) with h | h
  · apply Cut.scarce_sensor hj hE _ R m hR hm hzero
    unfold Cut.cutoff
    rw [h5, max_eq_right (show b ≤ j 8 from h)]
    exact h₂
  let v := passage hj hl
  apply Passage.global_test v hj hE hR hm hzero (budget hj) (hc E hEB.le) (ε := ε)
  refine ⟨hl,hB,he,?_,hreg,?_,?_,?_⟩
  · rw [h5]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  · rw [lt_div_iff₀ (by positivity), mul_comm] at hsmall
    exact hsmall.le
  · exact le_of_eq (div_mul_cancel₀ _ hn.ne')
  · change m * (E + Growth.Y k + ε * E * w.a) < ε * E
    have hd' : E + Growth.Y k + ε * E * w.a ≤ D := by
      unfold D
      gcongr
    refine (mul_le_mul_of_nonneg_left hd' hm).trans_lt ?_
    rw [div_mul_eq_mul_div,lt_div_iff₀ hp] at hg
    exact hg

end LeanTheory.CRN.Design.Critical.Copy

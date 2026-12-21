/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCritical

/-! # Detecting the critical tail in free OmpR-P -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical

open Phase Sensor Filter Set
open scoped Topology

variable {k : Fin 11 → ℝ} {E R : ℝ}

/-- A positive combination of the instantaneous deficit and three precursor pools.
The weights vanish successively at the observation time. -/
def probe (k : Fin 11 → ℝ) (R u : ℝ) (x : Fin 8 → ℝ) :=
  R - x 6 + k 8 * R * (u * x 0) + (k 8 * R * k 1 / 2) * (u ^ 2 * x 1) +
    (k 8 * R * k 1 * k 3 / 6) * (u ^ 3 * x 2)

private def M (k : Fin 11 → ℝ) (E R : ℝ) :=
  k 8 * E + k 7 + k 9 + k 0 + k 8 * R + k 1 + k 2 + k 3 + k 4

private theorem probe_drift (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R)
    (x : Fin 8 → ℝ) (hn : ∀ i, 0 ≤ x i) (hx : envzCons x = ![E, R])
    (u : ℝ) (hu : 0 ≤ u) :
    let v := velocity k 0 E R x
    0 ≤ -v 6 + k 8 * R * (-x 0 + u * v 0) +
      (k 8 * R * k 1 / 2) * (-2 * u * x 1 + u ^ 2 * v 1) +
      (k 8 * R * k 1 * k 3 / 6) * (-3 * u ^ 2 * x 2 + u ^ 3 * v 2) +
      M k E R * probe k R u x := by
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun hx 0
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun hx 1
  have hs : 0 ≤ R - x 6 := by linarith [hn 4,hn 5,hn 7]
  have h₀ := hk 0
  have h₁ := hk 1
  have h₂ := hk 2
  have h₃ := hk 3
  have h₄ := hk 4
  have h₇ := hk 7
  have h₈ := hk 8
  have h₉ := hk 9
  have h₁₀ := hk 10
  let v := velocity k 0 E R x
  have hS : k 8 * R * x 0 ≤ -v 6 + M k E R * (R - x 6) := by
    norm_num [v,velocity,envz_field,M]
    linarith only [mul_nonneg (mul_nonneg h₈.le
      (show 0 ≤ E - x 0 by linarith [hn 1,hn 2,hn 3,hn 5,hn 7])) hs,
      mul_nonneg h₇.le (show 0 ≤ R - x 6 - x 5 by linarith [hn 4,hn 7]),
      mul_nonneg h₉.le (show 0 ≤ R - x 6 - x 7 by linarith [hn 4,hn 5]),
      mul_nonneg (show 0 ≤ k 0 + k 8 * R + k 1 + k 2 + k 3 + k 4 by positivity) hs]
  have ha : k 1 * x 1 ≤ v 0 + M k E R * x 0 := by
    norm_num [v,velocity,envz_field,M]
    linarith only [mul_nonneg (mul_nonneg h₈.le hs) (hn 0),
      mul_nonneg (add_nonneg h₉.le h₁₀.le) (hn 7),
      mul_nonneg (show 0 ≤ k 8 * E + k 7 + k 9 + k 1 + k 2 + k 3 + k 4 by positivity) (hn 0)]
  have hz : k 3 * x 2 ≤ v 1 + M k E R * x 1 := by
    norm_num [v,velocity,envz_field,M]
    linarith only [mul_nonneg h₀.le (hn 0),mul_nonneg h₇.le (hn 5),
      mul_nonneg (show 0 ≤ k 8 * E + k 7 + k 9 + k 0 + k 8 * R + k 3 + k 4 by positivity) (hn 1)]
  have ht : 0 ≤ v 2 + M k E R * x 2 := by
    norm_num [v,velocity,envz_field,M]
    linarith only [mul_nonneg h₂.le (hn 1),
      mul_nonneg (show 0 ≤ k 8 * E + k 7 + k 9 + k 0 + k 8 * R + k 1 + k 2 by positivity) (hn 2)]
  unfold probe
  dsimp only
  unfold v at hS ha hz ht
  linarith only [hS,mul_le_mul_of_nonneg_left ha (show 0 ≤ k 8 * R * u by positivity),
    mul_le_mul_of_nonneg_left hz (show 0 ≤ k 8 * R * k 1 * u ^ 2 by positivity),
    mul_nonneg (show 0 ≤ k 8 * R * k 1 * k 3 * u ^ 3 by positivity) ht]

private theorem observe (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R)
    (y : ℝ → Fin 8 → ℝ) (hx : ∀ t, 0 ≤ t → envzCons (y t) = ![E, R])
    (hd : ∀ t, 0 ≤ t → HasDerivAt y (velocity k 0 E R (y t)) t)
    (hn : ∀ t, 0 ≤ t → 0 ≤ y t) (t : ℝ) (ht : 1 ≤ t) :
    probe k R 1 (y (t-1)) ≤ (R - y t 6) * Real.exp (M k E R) := by
  let f := fun s => probe k R (t-s) (y s) * Real.exp (M k E R * (s - (t-1)))
  have aux (s) (hs : s ∈ Icc (t-1) t) : ∃ b, HasDerivAt f b s ∧ 0 ≤ b := by
    have h : 0 ≤ s := (sub_nonneg.mpr ht).trans hs.1
    have dy := hasDerivAt_pi.mp (hd s h)
    have du := (hasDerivAt_id' s).const_sub t
    have dp := ((((dy 6).const_sub R).add ((du.mul (dy 0)).const_mul (k 8 * R))).add
      (((du.pow 2).mul (dy 1)).const_mul (k 8 * R * k 1 / 2))).add
      (((du.pow 3).mul (dy 2)).const_mul (k 8 * R * k 1 * k 3 / 6))
    have de := (((hasDerivAt_id' s).sub_const (t-1)).const_mul (M k E R)).exp
    refine ⟨_,dp.mul de,?_⟩
    have hb := probe_drift hk hE hR _ (hn s h) (hx s h) (t-s) (sub_nonneg.mpr hs.2)
    unfold probe at hb
    norm_num at hb ⊢
    linarith only [mul_nonneg hb (Real.exp_pos (M k E R * (s - (t-1)))).le]
  choose! b hb hp using aux
  have hl : t-1 < t := by linarith
  obtain ⟨s,hs,hs'⟩ := exists_hasDerivAt_eq_slope f b hl
    (fun s hs => (hb s hs).continuousAt.continuousWithinAt)
    (fun s hs => hb s (Ioo_subset_Icc_self hs))
  have hh := hp s (Ioo_subset_Icc_self hs)
  rw [hs',le_div_iff₀ (sub_pos.mpr hl),zero_mul,sub_nonneg] at hh
  simpa [f,probe] using hh


private theorem visible (hk : ∀ i, 0 < k i) (hR : 0 < R) :
    ∃ q : ℝ, 0 < q ∧ ∀ x : Fin 8 → ℝ, (∀ i, 0 ≤ x i) → envzCons x = ![E, R] →
      q * W k x ≤ probe k R 1 x := by
  obtain ⟨ha,ht,hb,_⟩ := coeff hk
  have h₈ := hk 8
  have h₁ := hk 1
  have h₃ := hk 3
  let q := min (min (1 / (1 + ratio k + β k)) (k 8 * R / (1 + ratio k)))
    (min (k 8 * R * k 1 / 2) ((k 8 * R * k 1 * k 3 / 6) / τ k))
  have hq : 0 < q := by unfold q; positivity
  refine ⟨q,hq,?_⟩
  intro x hn hx
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun hx 1
  have hh : q * (1 + ratio k + β k) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_left _ _))
  have hu : q ≤ 1 := by linarith only [hh,mul_pos hq ha,mul_pos hq hb]
  have he : q * (1 + ratio k) ≤ k 8 * R :=
    (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_right _ _))
  have hz : q ≤ k 8 * R * k 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hd : q * τ k ≤ k 8 * R * k 1 * k 3 / 6 :=
    (le_div_iff₀ ht).mp ((min_le_right _ _).trans (min_le_right _ _))
  norm_num [W,probe]
  linarith only [hr,mul_le_mul_of_nonneg_right hh (hn 7),mul_le_mul_of_nonneg_right he (hn 0),
    mul_le_mul_of_nonneg_right hz (hn 1),mul_le_mul_of_nonneg_right hd (hn 2),
    mul_le_mul_of_nonneg_right hu (add_nonneg (hn 4) (hn 5))]

/-- Matching reciprocal bounds for free OmpR-P itself at critical abundance.
The upper constant is independent of the start, as is the multiplier on W(0). -/
theorem output_tail (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R) (hs : R = Growth.Y k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y : ℝ → Fin 8 → ℝ, envzCons (y 0) = ![E, R] →
      (∀ t, 0 ≤ t → HasDerivAt y (velocity k 0 E R (y t)) t) →
      (∀ t, 0 ≤ t → 0 ≤ y t) → ∀ t, 1 ≤ t →
      c * W k (y 0) ≤ (1 + k 8 * β k * (t - 1) * W k (y 0)) * (R - y t 6) ∧
      t * (R - y t 6) ≤ C := by
  obtain ⟨q,hq,hv⟩ := visible (E := E) hk hR
  obtain ⟨b,hb,hu⟩ := critical_relaxation hk hE hR hs.le
  refine ⟨q / Real.exp (M k E R),2 / b,by positivity,by positivity,?_⟩
  intro y h₀ hd hn t ht
  have hx (s) (h : 0 ≤ s) : envzCons (y s) = ![E, R] := by
    funext i
    rw [finite_totals k 0 E R y s h (fun u h' => hd u h'.1),h₀]
    simp
  have hw := (hu y h₀ hd hn).2
  have ht' : 0 ≤ t := by linarith
  constructor
  · have h := sub_nonneg.mpr ht
    have h₁ := (hv _ (hn _ h) (hx _ h)).trans (observe hk hE hR y hx hd hn t ht)
    have h₂ := (hw _ h).2.2 hs
    have h₃ := add_nonneg zero_le_one (mul_nonneg (mul_nonneg (coeff hk).2.2.2.le h)
      (lower hk (y 0) (hn 0 le_rfl)).1)
    rw [div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left h₂ hq.le,mul_le_mul_of_nonneg_left h₁ h₃]
  have hr : y t 4 + y t 5 + y t 6 + y t 7 = R := congrFun (hx t ht') 1
  have hy : ∀ i, 0 ≤ y t i := hn _ ht'
  have hh : R - y t 6 ≤ W k (y t) := by
    linarith only [hr,(lower hk _ hy).2,hy 0,hy 1,mul_nonneg (coeff hk).2.1.le (hy 2)]
  rw [le_div_iff₀ hb]
  linarith only [(hw t ht').2.1,mul_le_mul_of_nonneg_left hh (mul_nonneg hb.le ht')]

end LeanTheory.CRN.Design.Critical

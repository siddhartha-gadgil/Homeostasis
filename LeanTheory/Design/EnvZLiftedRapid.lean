/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedExit

/-! # Global stability from removal kinetics alone -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

theorem capped_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak (Prod.fst '' T) (obs y i) (U i))
    {C : ℝ} (ht' : M 2 ≤ C) (hv : M 3 ≤ C) :
    U 0 ≤ 2 * M 5 + 4 * C := by
  have h₅ := (h 5).pos
  have h₃ : U 3 ≤ 2 * C := by
    obtain ⟨_,⟨p,hp,rfl⟩,he⟩ := (hu 3).attained
    have hid : obs y 3 p.1 = row k 0 y 2 p - row k 0 y 3 p := by
      norm_num [row,weight,value,changeRows]
    rw [← he,hid]
    exact (abs_sub _ _).trans (by
      linarith only [((h 2).bound p hp).trans ht',
        ((h 3).bound p hp).trans hv])
  have h₆ : U 6 ≤ 2 * M 5 := by
    obtain ⟨_,⟨p,hp,rfl⟩,he⟩ := (hu 6).attained
    have hid : obs y 6 p.1 = row k 0 y 5 p - p.2 := by
      norm_num [row,weight,value,changeRows]
    rw [← he,hid]
    exact (abs_sub _ _).trans (by
      linarith only [(h 5).bound p hp,
        (filter_bound hk hm hT h p hp).trans (filter_le hk hm h₅)])
  linarith only [nucleotide_stock hk hm hy hT.base hu,h₆,h₃]


theorem limited_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (ha : k 0 * Sensor.ratio k ≤ 2 * k 8 * R)
    (hsmall : (6 * m * R + 4 * k 8 * R * (4 * R + E)) * k 8 * (k 10 + m) <
      m ^ 2 * (k 9 + k 10 + m)) : Global k m E R := by
  obtain ⟨y,hy⟩ := Growth.equilibrium_exists hk hm hE hR
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ w hw
  obtain ⟨T,hT,hw'⟩ := bundle_exists hm y hS hw
  obtain ⟨p,hp,rfl⟩ := hw'
  have hx : p.1 ∈ Prod.fst '' T := ⟨_,hp,rfl⟩
  obtain ⟨M,h⟩ := row_peaks hT ⟨p,hp⟩ 0
  obtain ⟨U,hu⟩ := peaks hT.base ⟨_,hx⟩ y
  have hz : M 5 = 0 := by
    by_contra hn
    have hpos := lt_of_le_of_ne (h 5).pos (Ne.symm hn)
    have hs := add_pos (hk 10) hm
    have hid := div_mul_cancel₀ (k 10 * M 5) hs.ne'
    let C := M 5 + 4 * k 8 * R * M 5 / m
    have hc : m * C = m * M 5 + 4 * k 8 * R * M 5 := by
      unfold C
      rw [mul_add,mul_div_cancel₀ _ hm.ne']
    have hkr := mul_pos (hk 8) hR
    have hl : M 5 ≤ C := by
      apply le_of_mul_le_mul_left _ hm
      linarith only [hc,mul_pos hkr hpos]
    have hq : 2 * k 0 * Sensor.ratio k * M 5 ≤ m * C := by
      linarith only [hc,mul_le_mul_of_nonneg_right ha hpos.le,mul_pos hm hpos]
    obtain ⟨_,_,ht,hv,_⟩ := release_flat hk hm hy hT h hl hq
    have hx₀ : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
      congrFun (equilibrium_totals hm y hy.2) 0
    have he : y 0 ≤ E := by linarith only [hx₀,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    have hb : y 0 * (M 3 - M 5) ≤ E * (C - M 5) :=
      (mul_le_mul_of_nonneg_left (sub_le_sub hv (le_refl (M 5))) (hy.1 0).le).trans
        (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hl))
    linarith only [mul_lt_mul_of_pos_right hsmall hpos,
      mul_le_mul_of_nonneg_left (return_peak hk hm hy hT h hu) (mul_pos hm hs).le,
      mul_le_mul_of_nonneg_left (capped_stock hk hm hy hT h hu ht hv)
        (mul_pos hm (mul_pos hkr hs)).le,
      mul_le_mul_of_nonneg_left hb (mul_pos hm (mul_pos (hk 8) hs)).le,
      congrArg (fun z => k 8 * (4 * R + E) * (k 10 + m) * z) hc,
      congrArg (fun z => m * k 9 * z) hid]
  obtain ⟨ha,hz',ht,hv,hd⟩ := unshifted hk hm hy hT h hz.le (by simp [hz])
  simp only [hz,mul_zero,add_zero] at ha
  have he := filter_bound hk hm hT h p hp
  simp only [hz,mul_zero,zero_div,abs_nonpos_iff] at he
  apply Driven.recover hk hm hy hT.base hx
  intro i
  have hb := (h i).bound p hp
  simp only [row,he,mul_zero,add_zero] at hb
  apply abs_nonpos_iff.mp
  apply hb.trans
  fin_cases i <;> norm_num <;> first | assumption | exact hz.le


/-- Only the rates for formation, dissociation and catalysis of the removal
complex enter, with no comparison involving phosphorylation or transfer. -/
theorem rapid_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hs : 32 * k 8 * (R + E) ≤ k 9 + k 10)
    (ho : 32 * k 8 * E * k 10 ≤ m * (k 9 + k 10))
    (hl : (6 * m * R + 4 * k 8 * R * (4 * R + E)) * k 8 * (k 10 + m) <
      m ^ 2 * (k 9 + k 10 + m)) : Global k m E R := by
  rcases le_total (k 0 * Sensor.ratio k) (2 * k 8 * R) with ha|ha
  · exact limited_global hk hm hE hR ha hl
  exact Copy.Center.exit_global hk hm hE hR hs ho ha

/-- A single sufficient bound. For fixed growth, totals, removal association
and catalysis, all sufficiently large dissociation rates work. -/
theorem dissociation_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hs : 32 * k 8 * (R + E) * (m + k 8 * R) * (k 10 + m) ≤
      m ^ 2 * (k 9 + k 10)) : Global k m E R := by
  have hr := mul_pos (hk 8) hR
  have he := mul_pos (hk 8) hE
  have ht := mul_pos (hk 8) (add_pos hR hE)
  have hx := add_pos (hk 10) hm
  have hb : 32 * k 8 * (R + E) * m * (k 10 + m) ≤ m ^ 2 * (k 9 + k 10) := by
    linarith only [hs,mul_pos (mul_pos ht hr) hx]
  apply rapid_global hk hm hE hR
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
    linarith only [hb,mul_pos (mul_pos ht hm) (hk 10)]
  · apply le_of_mul_le_mul_left _ hm
    linarith only [hb,mul_pos (mul_pos hr hm) (hk 10),mul_pos ht (sq_pos_of_pos hm)]
  linarith only [hs,mul_pos (sq_pos_of_pos hm) hm,mul_pos (mul_pos hr hm) hx,
    mul_pos (mul_pos he hm) hx,mul_pos (mul_pos hr hr) hx,mul_pos (mul_pos hr he) hx]

/-- The dissociation threshold is uniform in the other eight rates. -/
theorem dissociation_threshold (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (b o : ℝ) (hb : 0 < b) (ho : 0 < o) :
    ∃ n : ℝ, 0 < n ∧ ∀ k : Fin 11 → ℝ, (∀ i, 0 < k i) →
      k 8 = b → k 10 = o → n ≤ k 9 → Global k m E R := by
  refine ⟨32 * b * (R + E) * (m + b * R) * (o + m) / m ^ 2,by positivity,?_⟩
  intro k hk h₈ h₁₀ hn
  apply dissociation_global hk hm hE hR
  rw [h₈,h₁₀,mul_comm (m ^ 2)]
  exact (div_le_iff₀ (sq_pos_of_pos hm)).mp (hn.trans (le_add_of_nonneg_right ho.le))

end LeanTheory.CRN.Design.Critical.Lifted

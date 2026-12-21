/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedRelease

/-! # Global stability under a product bound with unrestricted removal association -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

theorem release_peak (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak (Prod.fst '' T) (obs y i) (U i)) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ R ∧ m * M 5 + k 9 * (M 5 - k 10 * M 5 / (k 10 + m)) ≤
      k 8 * r * (U 0 - (M 5 - k 10 * M 5 / (k 10 + m))) + k 8 * y 0 * (M 3 - M 5) := by
  obtain ⟨p,hp,he⟩ := (h 5).attained
  obtain ⟨g,hg,hc,hd⟩ := hT.lift p hp
  have h₁ := hd 0
  rw [hg] at h₁
  have hz := stationary (u := row k 0 y 5)
    (du := fun z => motion k m 0 y z.1 (fun j => row k 0 y j z) z.2 5)
    hp (fun z hz => ((h 5).bound z hz).trans he.ge) g hg hc (row_deriv hk hm hy hT hp h₁ 0 5)
  have hid : (row k 0 y 1 p - row k 0 y 0 p) / Sensor.ratio k = obs y 0 p.1 := by
    have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
      (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
    rw [div_eq_iff hα.ne']
    norm_num [row,weight,value,changeRows,mul_comm]
  norm_num [motion,hid] at hz
  have hx : p.1 ∈ Prod.fst '' T := ⟨_,hp,rfl⟩
  have hr : p.1 6 ≤ R := by
    have ht : p.1 4 + p.1 5 + p.1 6 + p.1 7 = R := congrFun (hT.base.totals p.1 hx) 1
    linarith only [ht,hT.base.nonneg _ hx 4,hT.base.nonneg _ hx 5,hT.base.nonneg _ hx 7]
  refine ⟨p.1 6,hT.base.nonneg _ hx 6,hr,?_⟩
  have hR := mul_nonneg (hk 8).le (hT.base.nonneg _ hx 6)
  have hY := mul_pos (hk 8) (hy.1 0)
  have hb := abs_le.mp (filter_bound hk hm hT h p hp)
  have hu₀ := abs_le.mp ((hu 0).bound _ hx)
  have hv := abs_le.mp ((h 3).bound p hp)
  rcases le_total 0 (row k 0 y 5 p) with hs|hs
  · rw [abs_of_nonneg hs] at he
    rw [he] at hz
    linarith only [hz,mul_le_mul_of_nonneg_left hu₀.2 hR,
      mul_le_mul_of_nonneg_left hv.2 hY.le,mul_le_mul_of_nonneg_left hb.2 (hk 9).le,
      mul_le_mul_of_nonneg_left hb.2 hR]
  rw [abs_of_nonpos hs,neg_eq_iff_eq_neg] at he
  rw [he] at hz
  linarith only [hz,mul_le_mul_of_nonneg_left hu₀.1 hR,
    mul_le_mul_of_nonneg_left hv.1 hY.le,mul_le_mul_of_nonneg_left hb.1 (hk 9).le,
    mul_le_mul_of_nonneg_left hb.1 hR]

/-- The excess of the stock over the minimum signed displacement
of the complex at an oriented peak. -/
theorem release_excess (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak (Prod.fst '' T) (obs y i) (U i))
    (hs : k 0 ≤ k 10 + m) {d : ℝ}
    (hd : m * (2 * k 0 ^ 2 - m ^ 2) ≤ d * (k 0 + m) * (k 10 + m)) :
    m * (U 0 - (M 5 - k 10 * M 5 / (k 10 + m))) ≤ (4 * k 1 + d) * M 5 := by
  obtain ⟨p,hp,_⟩ := (h 5).attained
  obtain ⟨V,hv⟩ := row_peaks hT ⟨p,hp⟩ (k 0 / k 10)
  have he : V 5 = M 5 := by
    obtain ⟨x,hx,hx'⟩ := (h 5).attained
    obtain ⟨z,hz,hz'⟩ := (hv 5).attained
    exact le_antisymm (hz'.ge.trans ((h 5).bound z hz)) (hx'.ge.trans ((hv 5).bound x hx))
  have ht := release_stock hk hm hy hT hv hu hs
  rw [he] at ht
  have h₁ := add_pos (hk 0) hm
  have h₂ := add_pos (hk 10) hm
  apply le_of_mul_le_mul_left _ (mul_pos h₁ h₂)
  linarith only [mul_le_mul_of_nonneg_right hd (h 5).pos,
    mul_le_mul_of_nonneg_left ht h₂.le,
    congrArg (fun z => m * (2 * k 0 + m) * z * M 5) (div_mul_cancel₀ (k 0) h₂.ne'),
    congrArg (fun z => m * (k 0 + m) * z) (div_mul_cancel₀ (k 10 * M 5) h₂.ne')]

/-- An adjustable rate allowance for ADP release. -/
theorem release_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hs₀ : k 0 ≤ k 10 + m) {d : ℝ} (hd₀ : 0 ≤ d)
    (hd : m * (2 * k 0 ^ 2 - m ^ 2) ≤ d * (k 0 + m) * (k 10 + m))
    (hsmall : (d + 6 * k 1) * k 8 * R * (k 10 + m) <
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
    obtain ⟨r,hr,hr',he⟩ := release_peak hk hm hy hT h hu
    have hx' := release_excess hk hm hy hT h hu hs₀ hd
    have hc := add_nonneg (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (hk 1).le) hd₀
    linarith only [mul_lt_mul_of_pos_right hsmall hpos,
      mul_le_mul_of_nonneg_left he (mul_pos hm hs).le,
      mul_le_mul_of_nonneg_left hx' (mul_nonneg (mul_pos (hk 8) hs).le hr),
      mul_le_mul_of_nonneg_left hr' (mul_nonneg hc (mul_pos (mul_pos (hk 8) hs) hpos).le),
      mul_le_mul_of_nonneg_left (pool hk hm hR hy hT h) (mul_pos (hk 8) hs).le,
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

/-- A product condition uniform over catalytic rates, both complex
dissociation rates, the transfer branch and all sensor abundances. -/
theorem slow_release_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hR : 0 < R)
    (ha : 2 * k 0 ^ 2 ≤ m ^ 2) (hsmall : 6 * k 1 * k 8 * R ≤ m ^ 2) :
    ∀ E, 0 < E → Global k m E R := by
  intro E hE
  have h₀ : k 0 ≤ k 10 + m := by
    have hb : k 0 ≤ m := by
      apply le_of_mul_le_mul_left _ (add_pos (hk 0) hm)
      linarith only [ha,sq_nonneg (k 0)]
    exact hb.trans (le_add_of_nonneg_left (hk 10).le)
  apply release_global hk hm hE hR h₀ (d := 0) le_rfl
  · simpa only [zero_mul] using mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr ha)
  linarith only [mul_le_mul_of_nonneg_right hsmall (add_pos (hk 10) hm).le,
    mul_pos (sq_pos_of_pos hm) (hk 9)]

/-- Catalytic removal can substitute for a slow ADP release rate. -/
theorem fast_removal_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hR : 0 < R)
    (hs : k 0 ≤ k 10 + m)
    (hsmall : (2 * m * k 0 + 6 * k 1 * (k 10 + m)) * k 8 * R ≤ m ^ 2 * (k 10 + m)) :
    ∀ E, 0 < E → Global k m E R := by
  intro E hE
  have hp := add_pos (hk 10) hm
  have he := div_mul_cancel₀ (2 * m * k 0) hp.ne'
  apply release_global hk hm hE hR hs (d := 2 * m * k 0 / (k 10 + m))
    (div_nonneg (mul_nonneg (by positivity) (hk 0).le) hp.le)
  · linarith only [congrArg (fun z => z * (k 0 + m)) he,
      mul_pos (sq_pos_of_pos hm) (hk 0),pow_pos hm 3]
  linarith only [hsmall,congrArg (fun z => z * k 8 * R) he,mul_pos (sq_pos_of_pos hm) (hk 9)]

end LeanTheory.CRN.Design.Critical.Lifted

/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedFast

/-! # A symmetric comparison between release and removal -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

theorem augmented_return (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    {W : ℝ} (hw : Peak T (augmented y) W) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ R ∧ m * M 5 + k 9 * (M 5 - k 10 * M 5 / (k 10 + m)) ≤
      k 8 * r * (W - M 5) + k 8 * y 0 * (M 3 - M 5) := by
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
  have hu₀ := abs_le.mp (hw.bound p hp)
  unfold augmented at hu₀
  have hv := abs_le.mp ((h 3).bound p hp)
  rcases le_total 0 (row k 0 y 5 p) with hs|hs
  · rw [abs_of_nonneg hs] at he
    rw [he] at hz
    linarith only [hz,mul_le_mul_of_nonneg_left hu₀.2 hR,
      mul_le_mul_of_nonneg_left hv.2 hY.le,mul_le_mul_of_nonneg_left hb.2 (hk 9).le]
  rw [abs_of_nonpos hs,neg_eq_iff_eq_neg] at he
  rw [he] at hz
  linarith only [hz,mul_le_mul_of_nonneg_left hu₀.1 hR,
    mul_le_mul_of_nonneg_left hv.1 hY.le,mul_le_mul_of_nonneg_left hb.1 (hk 9).le]

/-- Keep the catalytic contribution divided by the ADP release rate. -/
theorem fast_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hs₀ : m ≤ 2 * k 0) {d : ℝ} (hd₀ : 0 ≤ d)
    (hd : m * (2 * k 10 - m) ≤ d * (k 0 + m))
    (hsmall : (d + 6 * k 1) * k 8 * R * (k 10 + m) <
      m ^ 2 * (k 9 + k 10 + m)) : Global k m E R := by
  obtain ⟨y,hy⟩ := Growth.equilibrium_exists hk hm hE hR
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ w hw
  obtain ⟨T,hT,hw'⟩ := bundle_exists hm y hS hw
  obtain ⟨p,hp,rfl⟩ := hw'
  have hx : p.1 ∈ Prod.fst '' T := ⟨_,hp,rfl⟩
  obtain ⟨M,h⟩ := row_peaks hT ⟨p,hp⟩ 0
  obtain ⟨W,hw⟩ := augmented_peak hT ⟨p,hp⟩
  have hz : M 5 = 0 := by
    by_contra hn
    have hpos := lt_of_le_of_ne (h 5).pos (Ne.symm hn)
    have hs := add_pos (hk 10) hm
    have hid := div_mul_cancel₀ (k 10 * M 5) hs.ne'
    obtain ⟨r,hr,hr',he⟩ := augmented_return hk hm hy hT h hw
    have hx' := augmented_excess hk hm hy hT h hw hs₀ hd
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


/-- Pay for the slower reaction only to the extent that twice its
rate exceeds dilution. The denominator uses the faster reaction. -/
theorem separation (hk : ∀ i, 0 < k i) (hm : 0 < m) (hR : 0 < R)
    {d : ℝ} (hd₀ : 0 ≤ d)
    (hd : m * (2 * min (k 0) (k 10) - m) ≤ d * (max (k 0) (k 10) + m))
    (hsmall : (d + 6 * k 1) * k 8 * R * (k 10 + m) <
      m ^ 2 * (k 9 + k 10 + m)) : ∀ E, 0 < E → Global k m E R := by
  intro E hE
  rcases le_total (k 0) (k 10) with h|h
  · rw [min_eq_left h,max_eq_right h] at hd
    apply release_global hk hm hE hR (h.trans (le_add_of_nonneg_right hm.le)) hd₀ _ hsmall
    linarith only [mul_le_mul_of_nonneg_left hd (add_pos (hk 0) hm).le,
      mul_pos (sq_pos_of_pos hm) (hk 0)]
  rw [min_eq_right h,max_eq_left h] at hd
  rcases le_total m (2 * k 0) with ha|ha
  · exact fast_global hk hm hE hR ha hd₀ hd hsmall
  have hb : k 0 ≤ m := by linarith only [ha,hk 0]
  apply release_global hk hm hE hR (hb.trans (le_add_of_nonneg_left (hk 10).le)) hd₀ _ hsmall
  apply le_trans _ (mul_nonneg (mul_nonneg hd₀ (add_pos (hk 0) hm).le) (add_pos (hk 10) hm).le)
  apply mul_nonpos_of_nonneg_of_nonpos hm.le
  linarith only [mul_le_mul_of_nonneg_left ha (hk 0).le,mul_le_mul_of_nonneg_left hb hm.le]

def allowance (A O m : ℝ) : ℝ :=
  m * max 0 (2 * min A O - m) / (max A O + m)

/-- One condition covering either ordering, uniform in sensor abundance. -/
theorem symmetric_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hR : 0 < R)
    (hsmall : (allowance (k 0) (k 10) m + 6 * k 1) * k 8 * R ≤ m ^ 2) :
    ∀ E, 0 < E → Global k m E R := by
  have hp := add_pos (lt_of_lt_of_le (hk 0) (le_max_left (k 0) (k 10))) hm
  apply separation hk hm hR (d := allowance (k 0) (k 10) m)
  · exact div_nonneg (mul_nonneg hm.le (le_max_left _ _)) hp.le
  · unfold allowance
    rw [div_mul_cancel₀ _ hp.ne']
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hm.le
  linarith only [mul_le_mul_of_nonneg_right hsmall (add_pos (hk 10) hm).le,
    mul_pos (sq_pos_of_pos hm) (hk 9)]

/-- Necessary conditions on a counterexample with a small binding product.
They localize the remaining problem to sensor excess and comparable
release and removal rates. -/
theorem failure_window (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hb : 12 * k 1 * k 8 * R ≤ m ^ 2) (hf : ¬ Global k m E R) :
    7 * R < E ∧ m ^ 2 < 2 * k 0 ^ 2 ∧ m < k 10 ∧
      m * (max (k 0) (k 10) + m) < 2 * k 8 * R * (2 * min (k 0) (k 10) - m) := by
  have hb' : 6 * k 1 * k 8 * R ≤ m ^ 2 := by linarith only [hb,sq_nonneg m]
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    exact hf (capture_global hk hm hE hR (by
      linarith only [hb,mul_le_mul_of_nonneg_left h (mul_pos (hk 1) (hk 8)).le]))
  · by_contra! h
    exact hf (slow_release_global hk hm hR h hb' E hE)
  · by_contra! h
    exact hf (all_sensor_totals hk hm hR h (by linarith only [hb,sq_nonneg m]) E hE)
  by_contra! h
  apply hf
  have hp := mul_pos (mul_pos (hk 8) hR) (show (0:ℝ) < 2 by norm_num)
  let d := m ^ 2 / (k 8 * R * 2)
  have he : d * (k 8 * R * 2) = m ^ 2 := div_mul_cancel₀ _ hp.ne'
  have hs : (d + 6 * k 1) * k 8 * R ≤ m ^ 2 := by linarith only [he,hb]
  apply separation hk hm hR (d := d) (div_nonneg (sq_nonneg _) hp.le) _ _ E hE
  · apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left h hm.le,
      congrArg (fun z => z * (max (k 0) (k 10) + m)) he]
  linarith only [mul_le_mul_of_nonneg_right hs (add_pos (hk 10) hm).le,
    mul_pos (sq_pos_of_pos hm) (hk 9)]

end LeanTheory.CRN.Design.Critical.Lifted

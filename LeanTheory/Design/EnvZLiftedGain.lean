/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedSplit
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A two-rate global theorem from the exact response -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

open Real

theorem residual_direct (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {S : Set Pair} (hS : Split k m E R y T S)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    (hq : 2 * productive k * M 5 ≤ m * M 5) {p : Pair} (hp : p ∈ S) :
    m * |residual y p| ≤ 4 * k 1 * M 5 := by
  obtain ⟨L,hL⟩ := peak hS.compact ⟨p,hp⟩ (residual_cont y).continuousOn
  obtain ⟨w,hw,he⟩ := hL.attained
  have hw' : w.1.1 ∈ (fun z : Pair => z.1.1) '' S := ⟨_,hw,rfl⟩
  obtain ⟨U,hu⟩ := peaks hS.core ⟨_,hw'⟩ y
  have hb (z) (hz : z ∈ S) : m * |z.2| ≤ 2 * k 0 * M 5 := by
    linarith only [(ideal_stock hk hm hT hS h hz).1,mul_nonneg (hk 0).le (abs_nonneg z.2)]
  have hx : m * U 0 ≤ m * L + 2 * k 0 * M 5 := by
    obtain ⟨_,⟨z,hz,rfl⟩,hz'⟩ := (hu 0).attained
    have hid : obs y 0 z.1.1 = residual y z + z.2 := by simp [residual]
    rw [← hz',hid]
    linarith only [hb z hz,mul_le_mul_of_nonneg_left
      ((abs_add_le _ z.2).trans (add_le_add (hL.bound z hz) (le_refl _))) hm.le]
  have h₃ : U 3 ≤ 2 * M 5 := by
    obtain ⟨_,_,ht,hv,_⟩ := unshifted hk hm hy hT h le_rfl hq
    obtain ⟨_,⟨z,hz,rfl⟩,hz'⟩ := (hu 3).attained
    have hid : obs y 3 z.1.1 = row k 0 y 2 z.1 - row k 0 y 3 z.1 := by
      norm_num [row,weight,value,changeRows]
    rw [← hz',hid]
    exact (abs_sub _ _).trans (by
      linarith only [((h 2).bound _ (hS.inside z hz)).trans ht,
        ((h 3).bound _ (hS.inside z hz)).trans hv])
  have hu₂ : U 2 ≤ U 0 + U 3 := by
    obtain ⟨x,hx,he,hd⟩ := at_peak hS.core (hu 2)
    rw [equation hm hy hS.core x hx] at hd
    norm_num [rhs] at hd
    have hc := Driven.conservation hm hy hS.core hx
    have hl := congrArg (fun z => k 2 * z) hc
    apply le_of_mul_le_mul_left _ (hk 2)
    have hs := mul_nonneg (add_pos (add_pos (hk 3) (hk 4)) hm).le (hu 2).pos
    rw [← he] at hs ⊢
    rcases le_total 0 (obs y 2 x) with hp|hp
    · rw [abs_of_nonneg hp] at hs ⊢
      linarith only [hd,hl,hs,mul_le_mul_of_nonneg_left
        (add_le_add (abs_le.mp ((hu 0).bound x hx)).1 (abs_le.mp ((hu 3).bound x hx)).1) (hk 2).le]
    rw [abs_of_nonpos hp] at hs ⊢
    linarith only [hd,hl,hs,mul_le_mul_of_nonneg_left
      (add_le_add (abs_le.mp ((hu 0).bound x hx)).2 (abs_le.mp ((hu 3).bound x hx)).2) (hk 2).le]
  obtain ⟨g,hg,hc,hd⟩ := hS.lift w hw
  have ht := hd 0
  rw [hg] at ht
  have ds : HasDerivAt (fun t => (g t).2) (idealField k m E R y w).2 0 := ht.snd
  have hz := stationary (u := residual y)
    (du := fun z => Filters.speed k m E R 0 z.1.1 - (idealField k m E R y z).2)
    hw (fun z hz => (hL.bound z hz).trans he.ge) g hg hc
    ((Filters.derivative y 0 ht.fst.fst).sub ds)
  rw [equation hm hy hS.core w.1.1 hw'] at hz
  norm_num [rhs,idealField] at hz
  have hid : (m + k 0 + k 1) * residual y w =
      -(k 1) * (w.2 + (obs y 2 w.1.1 + obs y 3 w.1.1)) := by
    unfold residual
    linarith only [hz,congrArg (fun z => k 1 * z) (Driven.conservation hm hy hS.core hw')]
  have hv := congrArg abs hid
  rw [abs_mul,abs_of_pos (add_pos (add_pos hm (hk 0)) (hk 1)),he,abs_mul,abs_neg,
    abs_of_pos (hk 1)] at hv
  have hh : (m + k 0 + k 1) * L ≤ k 1 * (|w.2| + (U 2 + U 3)) := by
    rw [hv]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (le_refl _)
      ((abs_add_le _ _).trans (add_le_add ((hu 2).bound _ hw') ((hu 3).bound _ hw'))))) (hk 1).le
  apply (mul_le_mul_of_nonneg_left (hL.bound p hp) hm.le).trans
  apply le_of_mul_le_mul_left _ (add_pos hm (hk 0))
  linarith only [mul_le_mul_of_nonneg_left hh hm.le,
    mul_le_mul_of_nonneg_left (hb w hw) (hk 1).le,
    mul_le_mul_of_nonneg_left hu₂ (mul_pos hm (hk 1)).le,
    mul_le_mul_of_nonneg_left hx (hk 1).le,
    mul_le_mul_of_nonneg_left h₃ (mul_pos hm (hk 1)).le]

theorem split_excess (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    {W : ℝ} (hw : Peak T (augmented y) W) :
    m * (W - M 5) ≤ (4 * k 1 + 2 * exp (-2) * m) * M 5 := by
  obtain ⟨p,hp,he⟩ := hw.attained
  obtain ⟨S,hS,w,hw',rfl⟩ := split_exists hk hm hT hp
  have hY : m * |residual y w| ≤ 4 * k 1 * M 5 := by
    rcases le_total (2 * productive k * M 5) (m * M 5) with hq|hq
    · exact residual_direct hk hm hy hT hS h hq hw'
    exact residual_rows hk hm hy hT hS h hq hw'
  have hid : augmented y w.1 = residual y w + (w.2 + w.1.2) := by
    unfold augmented residual
    ring
  rw [← he,hid]
  have hx := (ideal_stock hk hm hT hS h hw').2
  linarith only [hY,mul_le_mul_of_nonneg_left
    ((abs_add_le (residual y w) _).trans (add_le_add (le_refl _) hx)) hm.le]

theorem response_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hsmall : (2 * exp (-2) * m + 6 * k 1) * k 8 * R * (k 10 + m) <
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
    have hx' := split_excess hk hm hy hT h hw
    have hc : 0 ≤ 4 * k 1 + 2 * exp (-2) * m := by have := hk 1; positivity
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

/-- Only two kinetic inputs are required, with no comparison between
the turnover rates or protein abundances. -/
theorem two_rate_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hR : 0 < R)
    (hsmall : (2 * exp (-2) * m + 6 * k 1) * k 8 * R ≤ m ^ 2) :
    ∀ E, 0 < E → Global k m E R := by
  intro E hE
  apply response_global hk hm hE hR
  linarith only [mul_le_mul_of_nonneg_right hsmall (add_pos (hk 10) hm).le,
    mul_pos (sq_pos_of_pos hm) (hk 9)]


/-- A rational box allowing the maximal pseudo-first-order association
rate to reach three times the growth rate. -/
theorem triple_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hR : 0 < R)
    (hb : 100 * k 1 ≤ m) (hy : k 8 * R ≤ 3 * m) :
    ∀ E, 0 < E → Global k m E R := by
  have he : exp (-2) ≤ 41 / 300 := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _),show (2:ℝ) = 1 + 1 by norm_num,exp_add]
    linarith only [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2.7182818283) exp_one_gt_d9.le]
  have hs : 2 * exp (-2) * m + 6 * k 1 ≤ m / 3 := by
    linarith only [hb,mul_le_mul_of_nonneg_right he hm.le]
  apply two_rate_global hk hm hR
  rw [mul_assoc]
  exact (mul_le_mul hs hy (mul_pos (hk 8) hR).le (by positivity)).trans_eq (by ring)

end LeanTheory.CRN.Design.Critical.Lifted

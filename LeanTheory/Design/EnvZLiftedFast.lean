/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedCutoff

/-! # Adding filtered removal to the ADP stock -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

def augmented (y : State) (p : Point) := obs y 0 p.1 + p.2

theorem augmented_peak (hT : Bundle k m E R y T) (hne : T.Nonempty) :
    ∃ W, Peak T (augmented y) W := by
  have hf : Continuous (augmented y) := ((Filters.cont y 0).comp continuous_fst).add continuous_snd
  exact peak hT.compact hne hf.continuousOn

/-- The unshifted comparison bounds the free row even when a different
shift is used in the ADP row. -/
theorem augmented_rows (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    {W : ℝ} (hw : Peak T (augmented y) W) :
    m * (k 0 + m) * W ≤ m * (k 0 + 2 * k 10) * M 5 + (2 * k 0 + m) *
      k 1 * (2 * M 5) ∨ 2 * productive k * M 5 ≤ m * M 5 := by
  rcases le_total (2 * productive k * M 5) (m * M 5) with hq|hq
  · exact Or.inr hq
  left
  let c := 2 * productive k * M 5 / m
  have hc : m * c = 2 * productive k * M 5 := mul_div_cancel₀ _ hm.ne'
  have hc' : M 5 ≤ c := le_of_mul_le_mul_left (hq.trans_eq hc.symm) hm
  have hz := (unshifted hk hm hy hT h hc' hc.ge).2.1
  obtain ⟨w,hw',_⟩ := hw.attained
  obtain ⟨V,hv⟩ := row_peaks hT ⟨w,hw'⟩ (-1)
  have h₁ : V 1 ≤ c := by
    obtain ⟨p,hp,he⟩ := (hv 1).attained
    exact he.ge.trans (((h 1).bound p hp).trans hz)
  have h₅ : V 5 ≤ M 5 := by
    obtain ⟨p,hp,he⟩ := (hv 5).attained
    exact he.ge.trans ((h 5).bound p hp)
  have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have h₀ : (k 0 + m) * V 0 ≤ k 0 * c + Sensor.ratio k * ((k 0 + 2 * k 10) * M 5) := by
    obtain ⟨_,_,u,e,hu,_,he₂,hi,he⟩ :=
      oriented_row hk hm hy hT hv (filter_bound hk hm hT h) 0
    norm_num [motion,hi] at he
    linarith only [he,mul_le_mul_of_nonneg_left ((hu 1).2.trans h₁) (hk 0).le,
      mul_le_mul_of_nonneg_left ((neg_le_neg h₅).trans (hu 5).1)
        (mul_pos hα (add_pos (hk 0) (hk 10))).le,
      mul_le_mul_of_nonneg_left (he₂.trans (filter_le hk hm (h 5).pos))
        (mul_pos hα (hk 10)).le]
  have hW : Sensor.ratio k * W ≤ c + V 0 := by
    obtain ⟨p,hp,he⟩ := hw.attained
    have hid : Sensor.ratio k * augmented y p = row k 0 y 1 p - row k (-1) y 0 p := by
      norm_num [row,weight,value,changeRows,augmented]
      ring
    rw [← he,← abs_of_pos hα,← abs_mul,hid]
    exact (abs_sub _ _).trans (add_le_add (((h 1).bound p hp).trans hz) ((hv 0).bound p hp))
  apply le_of_mul_le_mul_left _ hα
  rw [← Driven.supply hk] at hc
  linarith only [mul_le_mul_of_nonneg_left hW (mul_pos hm (add_pos (hk 0) hm)).le,
    mul_le_mul_of_nonneg_left h₀ hm.le,congrArg (fun z => (2 * k 0 + m) * z) hc]


theorem augmented_direct (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    {W : ℝ} (hw : Peak T (augmented y) W)
    (hq : 2 * productive k * M 5 ≤ m * M 5) :
    (k 0 + m) * W ≤ (k 0 + 2 * k 10 + 6 * k 1) * M 5 := by
  obtain ⟨p,hp,he⟩ := hw.attained
  have hp' : p.1 ∈ Prod.fst '' T := ⟨_,hp,rfl⟩
  obtain ⟨U,hu⟩ := peaks hT.base ⟨_,hp'⟩ y
  have hb (z) (hz : z ∈ T) := (filter_bound hk hm hT h z hz).trans (filter_le hk hm (h 5).pos)
  have hx : U 0 ≤ W + M 5 := by
    obtain ⟨_,⟨z,hz,rfl⟩,hz'⟩ := (hu 0).attained
    rw [← hz',← add_sub_cancel_right (obs y 0 z.1) z.2]
    exact (abs_sub _ _).trans (add_le_add (hw.bound z hz) (hb z hz))
  have h₃ : U 3 ≤ 2 * M 5 := by
    obtain ⟨_,_,ht,hv,_⟩ := unshifted hk hm hy hT h le_rfl hq
    obtain ⟨_,⟨z,hz,rfl⟩,hz'⟩ := (hu 3).attained
    have hid : obs y 3 z.1 = row k 0 y 2 z - row k 0 y 3 z := by
      norm_num [row,weight,value,changeRows]
    rw [← hz',hid]
    exact (abs_sub _ _).trans (by
      linarith only [((h 2).bound z hz).trans ht,((h 3).bound z hz).trans hv])
  have hu₂ : U 2 ≤ U 0 + U 3 := by
    obtain ⟨x,hx,he,hd⟩ := at_peak hT.base (hu 2)
    rw [equation hm hy hT.base x hx] at hd
    norm_num [rhs] at hd
    have hc := Driven.conservation hm hy hT.base hx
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
  obtain ⟨g,hg,hc,hd⟩ := hT.lift p hp
  have hd' := hd 0
  rw [hg] at hd'
  have ds : HasDerivAt (fun t => (g t).2) (field k m E R y p).2 0 := hd'.snd
  have hz := stationary (u := augmented y) (du := fun z => Filters.speed k m E R 0 z.1 +
    (field k m E R y z).2)
    hp (fun z hz => (hw.bound z hz).trans he.ge) g hg hc
    ((Filters.derivative y 0 hd'.fst).add ds)
  rw [equation hm hy hT.base p.1 hp'] at hz
  change rhs k m y p.1 (fun j => obs y j p.1) 0 +
    (k 10 * obs y 6 p.1 - m * p.2) = 0 at hz
  norm_num [rhs] at hz
  have hG := abs_le.mp ((h 5).bound p hp)
  change -M 5 ≤ obs y 6 p.1 + 1 * p.2 ∧ obs y 6 p.1 + 1 * p.2 ≤ M 5 at hG
  have hf := abs_le.mp (hb p hp)
  have ht := abs_le.mp ((hu 2).bound p.1 hp')
  have hv := abs_le.mp ((hu 3).bound p.1 hp')
  have hc' := congrArg (fun z => k 1 * z) (Driven.conservation hm hy hT.base hp')
  have hu' := mul_le_mul_of_nonneg_left hu₂ (hk 1).le
  have hX := mul_le_mul_of_nonneg_left hx (hk 1).le
  have hP := mul_le_mul_of_nonneg_left h₃ (hk 1).le
  unfold augmented at he
  rcases le_total 0 (obs y 0 p.1 + p.2) with hs|hs
  · rw [abs_of_nonneg hs] at he
    linarith only [hz,hc',hu',hX,hP,congrArg (fun z => (k 0 + k 1 + m) * z) he,
      mul_le_mul_of_nonneg_left hG.2 (add_pos (hk 0) (hk 10)).le,
      mul_le_mul_of_nonneg_left hf.1 (hk 10).le,mul_le_mul_of_nonneg_left hf.2 (hk 1).le,
      mul_le_mul_of_nonneg_left (add_le_add ht.1 hv.1) (hk 1).le]
  rw [abs_of_nonpos hs] at he
  linarith only [hz,hc',hu',hX,hP,congrArg (fun z => (k 0 + k 1 + m) * z) he,
    mul_le_mul_of_nonneg_left hG.1 (add_pos (hk 0) (hk 10)).le,
    mul_le_mul_of_nonneg_left hf.2 (hk 10).le,mul_le_mul_of_nonneg_left hf.1 (hk 1).le,
    mul_le_mul_of_nonneg_left (add_le_add ht.2 hv.2) (hk 1).le]

theorem augmented_excess (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    {W : ℝ} (hw : Peak T (augmented y) W)
    (ha : m ≤ 2 * k 0) {d : ℝ} (hd : m * (2 * k 10 - m) ≤ d * (k 0 + m)) :
    m * (W - M 5) ≤ (4 * k 1 + d) * M 5 := by
  apply le_of_mul_le_mul_left _ (add_pos (hk 0) hm)
  have hh := mul_le_mul_of_nonneg_right hd (h 5).pos
  rcases augmented_rows hk hm hy hT h hw with h₁|hq
  · linarith only [hh,h₁,mul_nonneg (mul_pos hm (hk 1)).le (h 5).pos]
  linarith only [hh,mul_le_mul_of_nonneg_left (augmented_direct hk hm hy hT h hw hq) hm.le,
    mul_le_mul_of_nonneg_right ha (mul_nonneg (hk 1).le (h 5).pos)]

end LeanTheory.CRN.Design.Critical.Lifted

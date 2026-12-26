/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenFilterEnergy

/-! # Sharper donor control at arbitrary sensor rates -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}


/-- Use the same compact trajectory for both filters, and retain the
relative weights of the two input errors. -/
theorem energy_gain (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) {P : ℝ} (hp : ∀ x ∈ S, x 3 ≤ P)
    {V : ℝ} (hv₀ : ∀ x ∈ S, |x 4 - y 4| ≤ V) :
    let g := k 7 * (k 5 * y 4) / (k 5 * y 4 + k 6 + k 7 + m)
    let f := k 4 * k 2 / (k 2 + k 3 + k 4 + m)
    (m + g + f) * M 3 ≤ 2 * (g * (P * V / y 4) + f * M 0) := by
  let L := k 5 * y 4 + k 6 + k 7 + m
  let g := k 7 * (k 5 * y 4) / L
  let W := P * V / y 4
  have ht := mul_pos (hk 5) (hy.1 4)
  have hL : 0 < L := add_pos (add_pos (add_pos ht (hk 6)) (hk 7)) hm
  have hg : 4 * (k 7 * (k 5 * y 4)) ≤ L ^ 2 := by
    have hs : k 5 * y 4 + k 7 ≤ L := by unfold L; linarith only [hk 6,hm]
    nlinarith only [sq_nonneg (k 5 * y 4 - k 7),mul_self_le_mul_self (add_pos ht (hk 7)).le hs]
  have hv := scaled (h 5) (k 7)
  rw [abs_of_pos (hk 7)] at hv
  have he (x) (hx : x ∈ S) :
      |k 7 * speed k m E R 5 x + L * (k 7 * obs y 5 x) -
        k 7 * (k 5 * y 4) * obs y 3 x| ≤ L * (g * W) := by
    have hp := hp x hx
    have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
    have hb := hv₀ x hx
    rw [equation hm hy hS x hx]
    have hi : L * (g * W) = k 7 * k 5 * (P * V) := by
      have hrp := hy.1 4
      unfold g W
      field_simp
    rw [hi]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul hp hb (abs_nonneg _) ((hS.nonneg x hx 3).trans hp))
      (mul_pos (hk 7) (hk 5)).le)
    have hid : k 7 * k 5 * (x 3 * |x 4 - y 4|) = |k 7 * k 5 * (x 3 * (x 4 - y 4))| := by
      rw [abs_mul,abs_of_pos (mul_pos (hk 7) (hk 5)),abs_mul,abs_of_nonneg (hS.nonneg x hx 3)]
    rw [hid]
    apply le_of_eq
    congr 1
    norm_num [rhs,L,obs,Filters.read]
    linear_combination -k 7 * k 5 * y 3 * (hr - hr')
  let K := k 2 + k 3 + k 4 + m
  have hK : 0 < K := add_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) hm
  have hq : 4 * (k 4 * k 2) ≤ K ^ 2 := by
    have hs : k 2 + k 4 ≤ K := by unfold K; linarith only [hk 3,hm]
    nlinarith only [sq_nonneg (k 2 - k 4),mul_self_le_mul_self (add_pos (hk 2) (hk 4)).le hs]
  have hw := scaled (h 2) (-k 4)
  rw [abs_neg,abs_of_pos (hk 4)] at hw
  have hf (x) (hx : x ∈ S) :
      |(-k 4) * speed k m E R 2 x + K * ((-k 4) * obs y 2 x) -
        k 4 * k 2 * obs y 3 x| ≤ K * (k 4 * k 2 / K * M 0) := by
    have hi : (-k 4) * speed k m E R 2 x + K * ((-k 4) * obs y 2 x) -
        k 4 * k 2 * obs y 3 x = k 4 * k 2 * obs y 0 x := by
      rw [equation hm hy hS x hx]
      norm_num [rhs,K]
      linarith only [congrArg (fun t => k 4 * k 2 * t) (conservation hm hy hS hx)]
    rw [hi,abs_mul,abs_of_pos (mul_pos (hk 4) (hk 2)),← mul_assoc,mul_div_cancel₀ _ hK.ne']
    exact mul_le_mul_of_nonneg_left ((h 0).bound x hx) (mul_pos (hk 4) (hk 2)).le
  have hd (x) (hx : x ∈ S) : speed k m E R 3 x =
      -m * obs y 3 x - k 7 * obs y 5 x - -k 4 * obs y 2 x := by
    rw [equation hm hy hS x hx]
    norm_num [rhs]
    ring
  let f := k 4 * k 2 / K
  have hga : 0 < g := div_pos (mul_pos (hk 7) ht) hL
  have hfa : 0 < f := div_pos (mul_pos (hk 4) (hk 2)) hK
  have hW : 0 ≤ W := by
    obtain ⟨x,hx,_⟩ := (h 0).attained
    exact div_nonneg (mul_nonneg ((hS.nonneg x hx 3).trans (hp x hx))
      ((abs_nonneg _).trans (hv₀ x hx))) (hy.1 4).le
  have p := paired hS y 3 5 (k 7)
  have q := paired hS y 3 2 (-k 4)
  have hD (x) (hx : x ∈ S) : |speed k m E R 3 x| ≤
      m * M 3 + k 7 * M 5 + k 4 * M 2 := by
    rw [hd x hx]
    apply (abs_sub _ _).trans
    apply add_le_add _ (hw.bound _ hx)
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_neg,abs_of_pos hm]
    exact add_le_add (mul_le_mul_of_nonneg_left ((h 3).bound _ hx) hm.le) (hv.bound _ hx)
  have hv' := (track p (h 3) hv hL (mul_pos (hk 7) ht).le hg hD he).1
  have hw' := (track q (h 3) hw hK (mul_pos (hk 4) (hk 2)).le hq hD hf).1
  refine excess_gain (da := speed k m E R 3) (db := fun x => k 7 * speed k m E R 5 x)
    (dc := fun x => -k 4 * speed k m E R 2 x) (L := L) (K := K)
    hS.compact p.first p.second q.second ?_ (h 3) hga hfa ?_ ?_
    (add_pos (add_pos hm hga) hfa) (mul_nonneg hga.le hW) (mul_nonneg hfa.le (h 0).pos)
    (fun x hx => (hv.bound x hx).trans hv') (fun x hx => (hw.bound x hx).trans hw') ?_ ?_ ?_
  · intro x hx
    obtain ⟨r,hr,hc,hr'⟩ := hS.lift x hx
    have h' := hr' 0
    rw [hr] at h'
    exact ⟨r,hr,hc,Filters.derivative y 3 h',(Filters.derivative y 5 h').const_mul _,
      (Filters.derivative y 2 h').const_mul _⟩
  · unfold g
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hL).mpr (by linarith only [hg])
  · unfold f
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hK).mpr (by linarith only [hq])
  · intro x hx
    linarith only [hd x hx]
  · intro x hx
    rw [mul_sub,← mul_assoc L g,show L * g = k 7 * (k 5 * y 4) from
      mul_div_cancel₀ _ hL.ne',← add_sub_assoc]
    exact he x hx
  · intro x hx
    rw [mul_sub,← mul_assoc K f,show K * f = k 4 * k 2 from
      mul_div_cancel₀ _ hK.ne',← add_sub_assoc]
    exact hf x hx


/-- A common input radius gives two radii for donor and three for
each of the transfer and ATP complexes. -/
theorem energy_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) {P : ℝ} (hp : ∀ x ∈ S, x 3 ≤ P)
    {V : ℝ} (hv₀ : ∀ x ∈ S, |x 4 - y 4| ≤ V)
    {D : ℝ} (hX : M 0 ≤ D) (hW : P * V / y 4 ≤ D) :
    M 3 ≤ 2 * D ∧ M 5 ≤ 3 * D ∧ M 2 ≤ 3 * D := by
  have hY : M 3 ≤ 2 * D := by
    have h₁ := mul_pos (hk 5) (hy.1 4)
    have hg := div_pos (mul_pos (hk 7) h₁)
      (add_pos (add_pos (add_pos h₁ (hk 6)) (hk 7)) hm)
    have hf := div_pos (mul_pos (hk 4) (hk 2))
      (add_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) hm)
    have hi := energy_gain hk hm hy hS h hp hv₀
    dsimp only at hi
    apply le_of_mul_le_mul_left _ (add_pos (add_pos hm hg) hf)
    linarith only [hi,mul_le_mul_of_nonneg_left hX hf.le,mul_le_mul_of_nonneg_left hW hg.le,
      mul_nonneg hm.le ((h 0).pos.trans hX)]
  have hc := (cascade_split hk hm hy hS h ((hS.nonneg _ (h 3).attained.choose_spec.1 3).trans
    (hp _ (h 3).attained.choose_spec.1)) hp ((abs_nonneg _).trans
      (hv₀ _ (h 3).attained.choose_spec.1)) hv₀).1
  refine ⟨hY,by linarith only [hc,hW,hY],?_⟩
  have ht' : y 2 / (y 1 + y 2) ≤ 1 :=
    (div_le_one (add_pos (hy.1 1) (hy.1 2))).mpr (by linarith only [hy.1 1])
  linarith only [nucleotide_atp hk hm hy hS h,hX,hY,
    mul_le_mul_of_nonneg_right ht' (add_nonneg (h 0).pos (h 3).pos)]

end LeanTheory.CRN.Design.Critical.Driven

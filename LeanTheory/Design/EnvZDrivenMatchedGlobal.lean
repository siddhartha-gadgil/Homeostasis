/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenMatched

/-! # The donor test with no nucleotide ordering -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- Under fast ADP release the matched weight controls both
the size of the ADP pool and its excess displacement. -/
theorem Matched.weight {n γ δ f : ℝ} (q : Matched k m y n γ δ f)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (ha : k 3 + k 4 ≤ k 0) (haS : y 0 ≤ 2 * (y 1 + y 2)) :
    max 1 n * y 0 ≤ 2 * (y 1 + y 2) ∧
      max 1 n * (M 0 - M 6) ≤ 2 * M 3 := by
  rcases le_total n 1 with hn|hn
  · rw [max_eq_left hn,one_mul,one_mul]
    exact ⟨haS,by linarith only [Lifted.nucleotide_stock hk hm hy hS h]⟩
  rw [max_eq_right hn]
  have hc : n * k 1 ≤ k 2 := q.capture.le.trans (mul_le_of_le_one_left (hk 2).le q.g1)
  constructor
  · have h₀ := hy.2 0
    have h₂ := hy.2 2
    have h₇ := hy.2 7
    norm_num [envz_field] at h₀ h₂ h₇
    have hi : (k 3 + k 4 + m) * y 0 ≤ k 1 * y 1 := by
      linarith only [h₀,h₇,mul_le_mul_of_nonneg_right ha (hy.1 0).le,mul_pos hm (hy.1 7)]
    apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 3) (hk 4)) hm)
    linarith only [mul_le_mul_of_nonneg_left hi q.hn.le,h₂,
      mul_le_mul_of_nonneg_right hc (hy.1 1).le,
      mul_pos (add_pos (add_pos (hk 3) (hk 4)) hm) (hy.1 1),mul_pos (hk 2) (hy.1 1)]
  rcases le_total (M 0) (M 6) with hx|hx
  · exact (mul_nonpos_of_nonneg_of_nonpos q.hn.le (sub_nonpos.mpr hx)).trans
      (mul_nonneg (by norm_num) (h 3).pos)
  have hb := residence_stock hk hm hy hS h (w := 1) zero_le_one le_rfl (by linarith only [ha])
  apply le_of_mul_le_mul_left _ (hk 1)
  linarith only [hb,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hx),
    mul_nonneg (add_pos (hk 0) hm).le (sub_nonneg.mpr hx)]

/-- Both the release-weighted stock peak and the regulator peak
contract in one common radius. -/
theorem matched_fast (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y)
    (ha : k 3 + k 4 ≤ k 0) (haS : y 0 ≤ 2 * (y 1 + y 2))
    (hr : R ≤ 1.43 * y 4) (hd : 1000 * (y 3 + y 5) ≤ y 4)
    (hp₀ : 8 * (y 1 + y 2) ≤ y 6 + y 7)
    (hfz : 99 * (y 3 + y 5) ≤ y 1 + y 2)
    (hi : 7 * R * y 7 ≤ y 0 * y 6) (ho : y 7 ≤ 0.018 * y 0)
    (hmin : ∀ {S : Set State}, Core k m E R S → ∀ x ∈ S, 0.42 * y 4 ≤ x 4) :
    Global k m E R := by
  obtain ⟨n,γ,δ,f,q⟩ := matched_exists hk hm hy
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ w hw
  obtain ⟨M,h⟩ := peaks_exist hS ⟨w,hw⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨w,hw⟩ y
  have hh : U 6 = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (hu 6).pos (Ne.symm hn)
    let P := y 6 + y 7
    let l := max 1 n
    let G := 0.04 * (y 1 + y 2)
    have hl : 0 < l := zero_lt_one.trans_le (le_max_left _ _)
    have hG : 0 < G := mul_pos (by norm_num) (add_pos (hy.1 1) (hy.1 2))
    have hP : 0 < P := add_pos (hy.1 6) (hy.1 7)
    let B := max (l * U 6 / G) (2.1 * U 4 / P)
    have hB : 0 < B := (div_pos (mul_pos hl hp) hG).trans_le (le_max_left _ _)
    have hH : l * U 6 ≤ G * B := by
      rw [mul_comm G,← div_le_iff₀ hG]
      exact le_max_left _ _
    have hV : 2.1 * U 4 ≤ P * B := by
      rw [mul_comm P,← div_le_iff₀ hP]
      exact le_max_right _ _
    have h₆ : U 6 ≤ G * B :=
      (le_mul_of_one_le_left (hu 6).pos (le_max_left 1 n)).trans hH
    have hw : U 0 - 2 * U 3 ≤ G * B := by
      linarith only [Lifted.nucleotide_stock hk hm hy hS hu,h₆]
    have hh : 20 * (y 3 + y 5) ≤ y 1 + y 2 := by
      linarith only [hfz,hy.1 3,hy.1 5]
    obtain ⟨hD,hW⟩ := relative_excess hk hm hy hS hu hr hh hd (hmin hS) hB.le hw hV
    obtain ⟨hA,hX⟩ := q.weight hk hm hy hS hu ha haS
    have hx : l * (U 0 - U 6) ≤ 0.03 * (y 1 + y 2) * B := by
      unfold l
      linarith only [hX,hD,mul_le_mul_of_nonneg_right hfz hB.le,
        mul_pos (add_pos (hy.1 1) (hy.1 2)) hB]
    have h₁ := matched_complex hk hm hy hS hu hB hi ho hV hl hA hx
    have h₀ : n * U 0 ≤ 0.07 * (y 1 + y 2) * B := by
      have hne : n ≤ l := le_max_right _ _
      unfold G at hH
      linarith only [hH,hx,mul_le_mul_of_nonneg_right hne (hu 0).pos]
    have hT : U 2 ≤ 0.19 * y 2 * B := by
      apply (nucleotide_atp hk hm hy hS hu).trans
      rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos (hy.1 1) (hy.1 2))]
      linarith only [mul_le_mul_of_nonneg_left hW (hy.1 2).le]
    have hv' := q.output_bound hk hm hy hS hu hB hp₀ hfz hD hT h₆ h₀
    have hlt : B < B := max_lt ((div_lt_iff₀ hG).mpr (by rw [mul_comm B]; exact h₁))
      ((div_lt_iff₀ hP).mpr (by rw [mul_comm B]; exact hv'))
    exact (lt_irrefl B) hlt
  have hz : M 5 = 0 := by
    obtain ⟨x,hx,he⟩ := (h 5).attained
    exact le_antisymm (he.ge.trans (((hu 6).bound x hx).trans_eq hh)) (h 5).pos
  obtain ⟨ha,hz',ht,hv,hd⟩ := comparison hk hm hy hS h (recycle_bounds hk hm hy)
  rw [hz,mul_zero] at ha hz' ht hv hd
  apply recover hk hm hy hS hw
  intro i
  apply abs_nonpos_iff.mp
  apply ((h i).bound w hw).trans
  fin_cases i <;> norm_num <;> first | assumption | exact hz.le

/-- Both sensor comparisons now involve only equilibrium pools.
The ATP-bound pool counts fully at every nucleotide ordering. -/
theorem matched_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hlow : 0.24 * R ≤ y 6 + y 7)
    (hfz : 99 * (y 3 + y 5) ≤ y 1 + y 2) (ho₀ : y 7 ≤ 0.018 * y 0) :
    Global k m E R := by
  rcases le_total (k 0) (k 3 + k 4) with ha|ha
  · exact residence_slow hk hm hE hy hr hp hlow ha hfz ho₀
  have hR : 0 < R := by linarith only [hr,hE]
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hd : y 3 + y 5 ≤ 0.01 * E := by
    linarith only [hfz,he,hy.1 2,hy.1 0,hy.1 7]
  have hh : 20 * (y 3 + y 5) ≤ y 1 + y 2 := by
    linarith only [hfz,hy.1 3,hy.1 5,hy.1 2]
  rcases le_total (2 * (y 1 + y 2)) (y 0) with haS|haS
  · apply cascade_global hk hm hE hy hr hp hh
    have hsmall : y 7 + 2 * (y 3 + y 5) ≤ 0.03 * y 0 := by
      linarith only [ho₀,hfz,haS,hy.1 2,hy.1 0]
    linarith only [mul_le_mul_of_nonneg_left hsmall hR.le,
      mul_le_mul_of_nonneg_left hlow (hy.1 0).le]
  have hl : y 7 ≤ 0.04 * y 0 := by linarith only [ho₀,hy.1 0]
  have hy6 : 0.23 * R ≤ y 6 := by
    linarith only [hr,he,ho₀,hlow,hE,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5]
  have hi : 7 * R * y 7 ≤ y 0 * y 6 := by
    linarith only [mul_le_mul_of_nonneg_left ho₀ hR.le,
      mul_le_mul_of_nonneg_left hy6 (hy.1 0).le,mul_pos hR (hy.1 0)]
  have hmin : ∀ {S : Set State}, Core k m E R S → ∀ x ∈ S, 0.42 * y 4 ≤ x 4 := by
    intro S hS x hz
    have relax (ht : 0.5 * y 4 ≤ x 4) : 0.42 * y 4 ≤ x 4 := by linarith only [ht,hy.1 4]
    rcases le_total (k 10 * y 7) (0.25 * m * R) with ho|ho
    · exact relax <| modest_floor hk hm hE hy hS hr hp
        (by linarith only [hl,hy.1 1,hy.1 2,hy.1 7]) ho hz
    have hs {T : Set State} (hT : Core k m E R T) (v) (hv : v ∈ T) :
        Sensor.ratio k * (v 0 + v 7) ≤ 1.2 * E :=
      (supply_ceiling hk hm hy hT hi ho₀ hfz hv).2 ha
    exact relax <| wide_floor hk hm hE hy hS hr hp ho hs
      (by linarith only [hy6,hr,hE]) hz
  refine matched_fast hk hm hE hR hy ha haS ?_ ?_ ?_ hfz hi ho₀ hmin
  · linarith only [hr,hr',hp,hd,hE,hy.1 0,hy.1 3,hy.1 7]
  · linarith only [hr,hr',hp,hd,hE,hy.1 0,hy.1 3,hy.1 7]
  linarith only [he,hr,hE,hlow,hy.1 0,hy.1 3,hy.1 5,hy.1 7]

/-- The effective ATP cycle rate suffices independently of ADP release. -/
theorem matched_test {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hlow : 0.24 * R ≤ y 6 + y 7)
    (hd : 99 * (k 2 * k 4 / (k 3 + k 4 + m + k 2)) ≤
      m + k 7 * (k 5 * (0.67 * R)) / (k 5 * (0.67 * R) + k 6 + k 7 + m))
    (hc : k 8 * (0.30 * R) ≤ 0.018 * (k 9 + k 10 + m)) :
    Global k m E R := by
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have hR : 0 < R := by linarith only [hr,hE]
  have hl : 0.67 * R ≤ y 4 := by
    linarith only [hr,hr',he,hp,hE,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₇ := hy.2 7
  norm_num [envz_field] at h₂ h₃ h₅ h₇
  apply matched_global hk hm hE hy hr hp hlow
  · let L := k 5 * y 4 + k 6 + k 7 + m
    let g := k 7 * (k 5 * y 4) / L
    have hL : 0 < L := add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 4)) (hk 6)) (hk 7)) hm
    have hg : 0 < g := div_pos (mul_pos (hk 7) (mul_pos (hk 5) (hy.1 4))) hL
    have hg' : k 7 * (k 5 * (0.67 * R)) / (k 5 * (0.67 * R) + k 6 + k 7 + m) ≤ g := by
      unfold g
      rw [div_le_div_iff₀ (add_pos (add_pos (add_pos
        (mul_pos (hk 5) (mul_pos (by norm_num) hR)) (hk 6)) (hk 7)) hm) hL]
      unfold L
      linarith only [mul_le_mul_of_nonneg_left hl (mul_pos (mul_pos (hk 7) (hk 5))
        (add_pos (add_pos (hk 6) (hk 7)) hm)).le]
    have hi : g * (y 3 + y 5) = k 7 * y 5 := by
      unfold g
      rw [div_mul_eq_mul_div,div_eq_iff hL.ne']
      unfold L
      linarith only [congrArg (fun t => k 7 * t) h₅]
    have hj : (m + g) * (y 3 + y 5) = k 4 * y 2 := by linarith only [hi,h₃,h₅]
    have hf : k 2 * k 4 / (k 3 + k 4 + m + k 2) *
        (y 1 + y 2) = k 4 * y 2 := by
      rw [div_mul_eq_mul_div,div_eq_iff (add_pos_of_pos_of_nonneg
        (add_pos (add_pos (hk 3) (hk 4)) hm) (hk 2).le).ne']
      linarith only [congrArg (fun t => k 4 * t) h₂]
    apply le_of_mul_le_mul_left _ (add_pos hm hg)
    linarith only [hj,hf,mul_le_mul_of_nonneg_right (hd.trans
      (add_le_add_right hg' m)) (add_nonneg (hy.1 1).le (hy.1 2).le)]
  apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
  linarith only [h₇,mul_le_mul_of_nonneg_right hc (hy.1 0).le,
    mul_le_mul_of_nonneg_left hp (mul_pos (hk 8) (hy.1 0)).le,
    mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 7)]

end LeanTheory.CRN.Design.Critical.Driven

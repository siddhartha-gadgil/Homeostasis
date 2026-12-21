/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenFloor

/-! # Control transfer by actual donor occupancy -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- Bound free phosphate donor using the weighted donor pool. -/
theorem donor_deviation (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : ∀ x ∈ S, 0.5 * y 4 ≤ x 4) {x} (hx : x ∈ S) :
    x 3 ≤ 2 * (y 3 + y 5) + 2 * ((y 3 + y 5) / (y 1 + y 2)) * (M 0 + M 3) := by
  let L := k 5 * y 4 + k 6 + k 7 + m
  let g := k 7 * (k 5 * y 4) / L
  let d := k 7 / (k 5 * y 4 + k 6 + k 7 + m)
  have hL := add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 4)) (hk 6)) (hk 7)) hm
  have hd : 0 < d := div_pos (hk 7) hL
  have hg : 0 < g := div_pos (mul_pos (hk 7) (mul_pos (hk 5) (hy.1 4))) hL
  have h₀ : d ≤ 1 := (div_le_one hL).mpr
    (by linarith only [mul_pos (hk 5) (hy.1 4),hk 6,hm])
  have h₁ : d * (k 5 * y 4 + k 6 + k 7 + m) = k 7 := div_mul_cancel₀ _ hL.ne'
  have h₂ : d * (k 5 * y 4) = g := div_mul_eq_mul_div _ _ _
  obtain ⟨v,hv,hl,hs⟩ := peak_linear hS hx (fun z => z 3 + z 5 - d * z 5)
    (by fun_prop) (by
      intro p w hp
      have h := hasDerivAt_pi.mp hp
      exact ((h 3).add (h 5)).sub ((h 5).const_mul d))
  norm_num [velocity,envz_field] at hs
  have hn := hS.nonneg v hv
  have hb : 0.5 * (m + g) * (v 3 + v 5) ≤ k 4 * v 2 := by
    linarith only [hs,congrArg (fun t => t * v 5) h₁,congrArg (fun t => t * v 3) h₂,
      congrArg (fun t => t * v 5) h₂,mul_le_mul_of_nonneg_left (hr v hv)
        (mul_nonneg (mul_pos hd (hk 5)).le (hn 3)),mul_nonneg hm.le (hn 3),
      mul_nonneg (add_pos hm hg).le (hn 5)]
  have hu : x 3 ≤ v 3 + v 5 := by
    linarith only [hl,mul_le_mul_of_nonneg_right h₀ (hS.nonneg x hx 5),mul_nonneg hd.le (hn 5)]
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₃ h₅
  have ha := nucleotide_atp hk hm hy hS h
  have hi : g * (y 3 + y 5) = k 7 * y 5 := by
    rw [show g = _ from (rfl : g = k 7 * (k 5 * y 4) / L),div_mul_eq_mul_div,
      div_eq_iff hL.ne']
    linarith only [congrArg (fun t => k 7 * t) h₅]
  have hj : (m + g) * (y 3 + y 5) = k 4 * y 2 := by linarith only [hi,h₃,h₅]
  have hT : k 4 * M 2 ≤ (m + g) * ((y 3 + y 5) / (y 1 + y 2) * (M 0 + M 3)) := by
    rw [← mul_assoc,← mul_div_assoc,hj,mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ha (hk 4).le
  apply le_of_mul_le_mul_left _ (add_pos hm hg)
  have hv' : v 2 - y 2 ≤ M 2 := (le_abs_self _).trans ((h 2).bound v hv)
  linarith only [hb,hT,hj,mul_le_mul_of_nonneg_left hv' (hk 4).le,
    mul_le_mul_of_nonneg_left hu (add_pos hm hg).le]

/-- Eliminate the free sensor peak through the ATP equation. -/
theorem bounded_split (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) {P : ℝ} (hp : 0 ≤ P)
    (hP : ∀ x ∈ S, x 3 ≤ P) {V : ℝ} (hv : 0 ≤ V)
    (hv₀ : ∀ x ∈ S, |x 4 - y 4| ≤ V) :
    let W := P * V / y 4
    M 5 ≤ M 3 + W ∧
    3 * M 3 ≤ 5 * ((y 3 + y 5) / (y 1 + y 2) * (M 0 + M 3) + W) := by
  intro W
  let L := k 5 * y 4 + k 6 + k 7 + m
  let g := k 7 * (k 5 * y 4) / L
  obtain ⟨hc,hu⟩ := free_input hk hm hy hS h hP hv₀
  have ht := mul_pos (hk 5) (hy.1 4)
  have hL : 0 < L := add_pos (add_pos (add_pos ht (hk 6)) (hk 7)) hm
  have hg : 0 < g := div_pos (mul_pos (hk 7) ht) hL
  have h₀ : g ≤ k 7 := by
    apply (div_le_iff₀ hL).mpr
    exact mul_le_mul_of_nonneg_left (by unfold L; linarith only [hk 6,hk 7,hm]) (hk 7).le
  have hw : 0 ≤ W := div_nonneg (mul_nonneg hp hv) (hy.1 4).le
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₂ h₃ h₅
  have ha := nucleotide_atp hk hm hy hS h
  have hi : g * (y 3 + y 5) = k 7 * y 5 := by
    rw [show g = _ from (rfl : g = k 7 * (k 5 * y 4) / L),div_mul_eq_mul_div,
      div_eq_iff hL.ne']
    unfold L
    linarith only [congrArg (fun t => k 7 * t) h₅]
  have hj : (m + g) * (y 3 + y 5) = k 4 * y 2 := by linarith only [hi,h₃,h₅]
  refine ⟨le_of_mul_le_mul_left (hc.trans (mul_le_mul_of_nonneg_right h₀
    (add_nonneg (h 3).pos hw))) (hk 7),?_⟩
  have hb : k 4 * M 2 ≤ (m + g) * ((y 3 + y 5) / (y 1 + y 2) * (M 0 + M 3)) := by
    rw [← mul_assoc,← mul_div_assoc,hj,mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ha (hk 4).le
  apply le_of_mul_le_mul_left _ (add_pos hm hg)
  linarith only [hu,hb,mul_nonneg hm.le hw]

/-- A weighted average of the donor and complex errors controls the ADP stock. -/
theorem occupancy_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) (ha : k 0 ≤ k 3 + k 4)
    (hr : R ≤ 1.5 * y 4)
    (hg : 4 * ((y 3 + y 5) / (y 1 + y 2)) +
      2 * ((y 3 + y 5) * ((recycle k y + k 10) / m) / y 4) ≤ 0.6)
    (hf : (recycle k y + k 10) / m * y 7 < y 6 + y 7) :
    M 0 ≤ M 6 := by
  by_contra! hx
  have hu : M 0 < M 3 := by
    apply lt_of_mul_lt_mul_left _ (mul_pos (hk 1) (hy.1 1)).le
    have hs := add_pos (hy.1 1) (hy.1 2)
    linarith only [nucleotide_full hk hm hy hS h ha,
      mul_lt_mul_of_pos_left hx (mul_pos hs (hk 0)),
      mul_nonneg (mul_pos hs hm).le (h 0).pos]
  let w := (recycle k y + k 10) / m
  let V := min (w * M 6) (0.5 * y 4)
  let D := y 3 + y 5
  let q := D / (y 1 + y 2)
  have hw : 0 < w := div_pos (add_pos (recycle_pos hk hy) (hk 10)) hm
  have hD : 0 < D := add_pos (hy.1 3) (hy.1 5)
  have hq : 0 < q := div_pos hD (add_pos (hy.1 1) (hy.1 2))
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hmin (x) (hx : x ∈ S) : 0.5 * y 4 ≤ x 4 := by
    linarith only [ht,hr,hf,recycle_floor hk hm hy hS hx,hy.1 5]
  have hv (x) (hx : x ∈ S) : |x 4 - y 4| ≤ V := by
    have ht' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    refine le_min (recycle_input hk hm hy hS h x hx) (abs_le.mpr ?_)
    constructor <;> linarith only [ht',hr,hmin x hx,hS.nonneg x hx 5,hS.nonneg x hx 6,
      hS.nonneg x hx 7]
  have hv₀ : 0 ≤ V := le_min (mul_nonneg hw.le (h 6).pos)
    (mul_nonneg (by norm_num) (hy.1 4).le)
  let P := 2 * D + 2 * q * (M 0 + M 3)
  have hp : 0 ≤ P := by
    have := (h 0).pos
    have := (h 3).pos
    unfold P
    positivity
  have hP (x) (hx : x ∈ S) : x 3 ≤ P := donor_deviation hk hm hy hS h hmin hx
  have hi := (bounded_split hk hm hy hS h hp hP hv₀ hv).2
  have hb : P * V / y 4 ≤ 2 * (D * w / y 4) * M 6 + q * (M 0 + M 3) := by
    rw [div_le_iff₀ (hy.1 4)]
    have he := div_mul_cancel₀ (D * w) (hy.1 4).ne'
    have v₁ : V ≤ w * M 6 := min_le_left _ _
    have v₂ : V ≤ 0.5 * y 4 := min_le_right _ _
    unfold P
    linarith only [congrArg (fun t => t * M 6) he,mul_le_mul_of_nonneg_left v₁ hD.le,
      mul_le_mul_of_nonneg_left v₂ (mul_nonneg hq.le (add_nonneg (h 0).pos (h 3).pos))]
  change 4 * q + 2 * (D * w / y 4) ≤ 0.6 at hg
  change 3 * M 3 ≤ 5 * (q * (M 0 + M 3) + P * V / y 4) at hi
  linarith only [hi,hb,mul_le_mul_of_nonneg_right hg (h 3).pos,
    mul_lt_mul_of_pos_left hu hq,mul_lt_mul_of_pos_left (hx.trans hu)
      (div_pos (mul_pos hD hw) (hy.1 4))]

/-- Convergence from steady production and occupancies. -/
theorem occupancy_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (ha : k 0 ≤ k 3 + k 4)
    (hr : R ≤ 1.5 * y 4)
    (hg : 4 * ((y 3 + y 5) / (y 1 + y 2)) +
      2 * ((y 3 + y 5) * ((recycle k y + k 10) / m) / y 4) ≤ 0.6)
    (hf : (recycle k y + k 10) / m * y 7 < y 6 + y 7) :
    Global k m E R := by
  let c := (recycle k y + k 10) / m
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hK := add_pos (add_pos (hk 9) (hk 10)) hm
  have hsmall : k 8 * y 0 * c < k 9 + k 10 + m + k 8 * y 0 := by
    apply lt_of_mul_lt_mul_right _ (hy.1 6).le
    linarith only [mul_lt_mul_of_pos_left hf hK,congrArg (fun t => (c - 1) * t) h₇]
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ w hw
  obtain ⟨M,h⟩ := peaks_exist hS ⟨w,hw⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨w,hw⟩ y
  have hV : U 4 ≤ c * U 6 := by
    obtain ⟨x,hx,he⟩ := (hu 4).attained
    obtain ⟨v,hv,he'⟩ := (h 5).attained
    have h₅ : M 5 ≤ U 6 := he'.ge.trans ((hu 6).bound v hv)
    have hq : 0 < recycle k y := recycle_pos hk hy
    exact he.ge.trans (((h 3).bound x hx).trans
      ((comparison hk hm hy hS h (recycle_bounds hk hm hy)).2.2.2.1.trans
        (mul_le_mul_of_nonneg_left h₅ (div_pos (add_pos hq (hk 10)) hm).le)))
  have hX := occupancy_stock hk hm hy hS hu ha hr hg hf
  have hh : U 6 = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (hu 6).pos (Ne.symm hn)
    obtain ⟨x,hx,u,hb,hi,he⟩ := oriented hm hy hS hu 6
    norm_num [rhs,hi] at he
    linarith only [he,mul_le_mul_of_nonneg_left ((hb 0).2.trans hX)
      (mul_nonneg (hk 8).le (hS.nonneg x hx 6)),
      mul_le_mul_of_nonneg_left ((hb 4).2.trans hV) (mul_pos (hk 8) (hy.1 0)).le,
      mul_lt_mul_of_pos_right hsmall hp]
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

end LeanTheory.CRN.Design.Critical.Driven

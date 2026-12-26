/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCoupledGlobal

/-! # Comparing ADP release to catalysis alone -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set Lifted

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}

variable {s δ : ℝ}

/-- In the slower branch the weighted contrast sees at most the
scaled excess stock plus the complex peak. -/
theorem BalanceRow.stock_contrast (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak S (obs y i) (U i))
    (ha : k 0 ≤ k 3 + k 4) (hX : n * (U 0 - U 6) ≤ B) (hB : 0 ≤ B) :
    ∀ z ∈ S, |γ * obs y 2 z - n * obs y 0 z| ≤ B + n * U 6 := by
  obtain ⟨v,hv,_⟩ := (hu 0).attained
  have hcont : Continuous (contrast k y) :=
    (continuous_const.mul (Filters.cont y 0)).sub (continuous_const.mul (Filters.cont y 2))
  obtain ⟨Z,hz⟩ := peak hS.compact ⟨v,hv⟩ hcont.continuousOn
  obtain ⟨x,hx,he⟩ := hz.attained
  obtain ⟨g,hg,hc,hd⟩ := hS.lift x hx
  have h := hd 0
  rw [hg] at h
  have hs := stationary (u := contrast k y)
    (du := fun z => k 2 * Filters.speed k m E R 0 z - k 1 * Filters.speed k m E R 2 z)
    hx (fun z hz' => (hz.bound z hz').trans he.ge) g hg hc
    (((Filters.derivative y 0 h).const_mul (k 2)).sub ((Filters.derivative y 2 h).const_mul (k 1)))
  rw [equation hm hy hS x hx,equation hm hy hS x hx] at hs
  norm_num [rhs] at hs
  have hd' := add_pos (hk 3) (hk 4)
  have h₆ := mul_le_mul_of_nonneg_left ((hu 6).bound x hx) (mul_pos (hk 0) (hk 2)).le
  have hid : (m + (k 3 + k 4)) * contrast k y x =
      k 2 * (k 3 + k 4 - k 0) * obs y 0 x + k 0 * k 2 * obs y 6 x := by
    unfold contrast
    linarith only [hs]
  have ht := congrArg abs hid
  rw [abs_mul,abs_of_pos (add_pos hm hd'),he] at ht
  have hq := mul_nonneg (hk 2).le (sub_nonneg.mpr ha)
  have hh := ht.le.trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg hq,abs_mul (k 0 * k 2),abs_of_pos (mul_pos (hk 0) (hk 2))] at hh
  have hz' : n * Z ≤ k 2 * (B + n * U 6) := by
    apply le_of_mul_le_mul_left _ (add_pos hm hd')
    have hj : (m + (k 3 + k 4)) * Z ≤ k 2 * (k 3 + k 4 - k 0) * U 0 +
        k 0 * k 2 * U 6 := by
      linarith only [hh,h₆,mul_le_mul_of_nonneg_left ((hu 0).bound x hx) hq]
    linarith only [mul_le_mul_of_nonneg_left hj q.hn₀.le,mul_le_mul_of_nonneg_left hX hq,
      mul_nonneg (mul_pos (add_pos hm (hk 0)) (hk 2)).le hB,
      mul_nonneg (mul_pos (mul_pos hm (hk 2)) q.hn₀).le (hu 6).pos]
  intro z hz₀
  apply le_of_mul_le_mul_left _ (hk 2)
  have heq : k 2 * (γ * obs y 2 z - n * obs y 0 z) = -n * contrast k y z := by
    unfold contrast
    linarith only [congrArg (fun t => t * obs y 2 z) q.hn]
  rw [← abs_of_pos (hk 2),← abs_mul,heq,abs_mul,abs_neg,abs_of_pos q.hn₀,abs_of_pos (hk 2)]
  exact (mul_le_mul_of_nonneg_left (hz.bound z hz₀) q.hn₀.le).trans hz'

/-- In the slower branch the weighted contrast sees at most the
ATP peak when ADP release keeps pace with catalysis. -/
theorem BalanceRow.slow_contrast (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak S (obs y i) (U i))
    (ha : k 0 ≤ k 3 + k 4) (hf : k 4 ≤ k 0 + m) :
    ∀ z ∈ S, |γ * obs y 2 z - n * obs y 0 z| ≤ U 2 + n * U 6 := by
  obtain ⟨v,hv,_⟩ := (hu 0).attained
  have hcont : Continuous (contrast k y) :=
    (continuous_const.mul (Filters.cont y 0)).sub (continuous_const.mul (Filters.cont y 2))
  obtain ⟨Z,hz⟩ := peak hS.compact ⟨v,hv⟩ hcont.continuousOn
  obtain ⟨x,hx,he⟩ := hz.attained
  obtain ⟨g,hg,hc,hd⟩ := hS.lift x hx
  have h := hd 0
  rw [hg] at h
  have hs := stationary (u := contrast k y)
    (du := fun z => k 2 * Filters.speed k m E R 0 z - k 1 * Filters.speed k m E R 2 z)
    hx (fun z hz' => (hz.bound z hz').trans he.ge) g hg hc
    (((Filters.derivative y 0 h).const_mul (k 2)).sub ((Filters.derivative y 2 h).const_mul (k 1)))
  rw [equation hm hy hS x hx,equation hm hy hS x hx] at hs
  norm_num [rhs] at hs
  have hd' := add_pos (hk 3) (hk 4)
  have h₆ := mul_le_mul_of_nonneg_left ((hu 6).bound x hx) (mul_pos (hk 0) (hk 2)).le
  have hid : (m + k 0) * contrast k y x =
      k 1 * (k 3 + k 4 - k 0) * obs y 2 x + k 0 * k 2 * obs y 6 x := by
    unfold contrast
    linarith only [hs]
  have ht := congrArg abs hid
  rw [abs_mul,abs_of_pos (add_pos hm (hk 0)),he] at ht
  have hq := mul_nonneg (hk 1).le (sub_nonneg.mpr ha)
  have hh := ht.le.trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg hq,abs_mul (k 0 * k 2),
    abs_of_pos (mul_pos (hk 0) (hk 2))] at hh
  have hi : n * k 1 * (k 3 + k 4 - k 0) ≤ (m + k 0) * k 2 := by
    rw [q.hn]
    linarith only [congrArg (fun t => t * k 2) q.hg,mul_le_mul_of_nonneg_right hf (hk 2).le,
      mul_nonneg (mul_nonneg (q.hl.trans q.lg) (hk 2).le) (add_pos hm (hk 0)).le]
  have hz' : n * Z ≤ k 2 * (U 2 + n * U 6) := by
    apply le_of_mul_le_mul_left _ (add_pos hm (hk 0))
    have hj : (m + k 0) * Z ≤ k 1 * (k 3 + k 4 - k 0) * U 2 + k 0 * k 2 * U 6 := by
      linarith only [hh,h₆,mul_le_mul_of_nonneg_left ((hu 2).bound x hx) hq]
    linarith only [mul_le_mul_of_nonneg_left hj q.hn₀.le,
      mul_le_mul_of_nonneg_right hi (hu 2).pos,
      mul_nonneg (mul_pos (mul_pos hm (hk 2)) q.hn₀).le (hu 6).pos]
  intro z hz₀
  apply le_of_mul_le_mul_left _ (hk 2)
  have heq : k 2 * (γ * obs y 2 z - n * obs y 0 z) = -n * contrast k y z := by
    unfold contrast
    linarith only [congrArg (fun t => t * obs y 2 z) q.hn]
  rw [← abs_of_pos (hk 2),← abs_mul,heq,abs_mul,abs_neg,abs_of_pos q.hn₀,abs_of_pos (hk 2)]
  exact (mul_le_mul_of_nonneg_left (hz.bound z hz₀) q.hn₀.le).trans hz'

/-- The weighted supply and the comparison to undiluted competition. -/
theorem BalanceRow.supply_scale (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hf' : k 4 ≤ k 0) (hα : 2 ≤ Sensor.ratio k) :
    n * (k 1 * y 1) ≤ (k 0 + m) * y 2 ∧ 2 * (k 1 * y 1) ≤ (k 0 + m) * y 2 := by
  have hf : k 4 ≤ k 0 + m := by linarith only [hf',hm]
  have h₂ := hy.2 2
  norm_num [envz_field] at h₂
  constructor
  · linarith only [congrArg (fun t => t * y 1) q.hn,
      congrArg (fun t => γ * t) h₂,congrArg (fun t => t * y 2) q.hg,
      mul_le_mul_of_nonneg_right hf (hy.1 2).le]
  unfold Sensor.ratio at hα
  rw [le_div_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))] at hα
  apply le_of_mul_le_mul_left _ (add_pos (hk 3) (hk 4))
  linarith only [mul_le_mul_of_nonneg_right hα (hy.1 1).le,
    congrArg (fun t => k 4 * t) h₂,
    mul_le_mul_of_nonneg_right hf' (mul_pos (add_pos (hk 3) (hk 4)) (hy.1 2)).le,
    mul_pos (mul_pos hm (hk 3)) (hy.1 2)]

/-- Either the catalytic bound or the effective ATP cycle bound
provides the two required pool comparisons. -/
theorem BalanceRow.cycle_scale (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hf : k 4 ≤ k 0 ∨ 1.25 * cycleRate k m ≤ k 0) (hα : 2 ≤ Sensor.ratio k) :
    n * (k 1 * y 1) ≤ (k 0 + m) * (y 1 + y 2) ∧
    2 * (k 1 * y 1) ≤ (k 0 + m) * (y 1 + y 2) ∧
    (k 2 ≤ 4 * (k 3 + k 4 + m) → 2.5 * (k 1 * y 1) ≤ (k 0 + m) * (y 1 + y 2)) := by
  have h₂ := hy.2 2
  norm_num [envz_field] at h₂
  have hzt (hc : k 2 ≤ 4 * (k 3 + k 4 + m)) : y 2 ≤ 4 * y 1 := by
    apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 3) (hk 4)) hm)
    linarith only [h₂,mul_le_mul_of_nonneg_right hc (hy.1 1).le]
  rcases hf with hf|hf
  · obtain ⟨hn,hb⟩ := q.supply_scale hk hm hy hf hα
    have hi := mul_pos (add_pos (hk 0) hm) (hy.1 1)
    refine ⟨by linarith only [hn,hi],by linarith only [hb,hi],?_⟩
    intro hc
    linarith only [hb,mul_le_mul_of_nonneg_left (hzt hc) (add_pos (hk 0) hm).le]
  have ht : n * (k 1 * y 1) = k 4 * y 2 := by
    linarith only [congrArg (fun t => t * y 1) q.hn,congrArg (fun t => γ * t) h₂,
      congrArg (fun t => t * y 2) q.hg]
  have hd : 2 * (k 1 * y 1) ≤ (k 4 + m) * y 2 := by
    unfold Sensor.ratio at hα
    rw [le_div_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))] at hα
    apply le_of_mul_le_mul_left _ (add_pos (hk 3) (hk 4))
    linarith only [mul_le_mul_of_nonneg_right hα (hy.1 1).le,
      congrArg (fun t => k 4 * t) h₂,mul_pos (mul_pos hm (hk 3)) (hy.1 2)]
  have hi : 1.25 * k 4 * y 2 ≤ k 0 * (y 1 + y 2) := by
    linarith only [cycle_balance hk hm hy,
      mul_le_mul_of_nonneg_right hf (add_pos (hy.1 1) (hy.1 2)).le]
  have hv := mul_pos (hk 4) (hy.1 2)
  have hw := mul_pos hm (hy.1 1)
  refine ⟨by linarith only [ht,hi,hv,hw,mul_pos hm (hy.1 2)],by linarith only [hd,hi,hv,hw],?_⟩
  intro hc
  linarith only [hd,hi,mul_le_mul_of_nonneg_left (hzt hc) hm.le]

variable {D : ℝ}

/-- The removal peak at any chosen scale. -/
theorem scaled_removal (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7) (hh : y 7 ≤ 0.04 * y 0)
    {b : ℝ} (hb : 0 < b)
    (hd : 0 ≤ D) (ht : b * (M 0 - M 6) ≤ D) (hv : b * y 0 * M 4 ≤ R * B) (hB : 0 ≤ B) :
    b * M 6 ≤ 0.17 * (D + B) := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hE : 0 < E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hR : 0 < R := by linarith only [hE,hr]
  let Q := k 9 + k 10 + m
  have hQ : 0 < Q := add_pos (add_pos (hk 9) (hk 10)) hm
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hkR : k 8 * R ≤ 0.17 * Q := by
    have hy₆ : 0.236 * R ≤ y 6 := by
      linarith only [hr,hp,hh,he,hE,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    apply le_of_mul_le_mul_right _ (hy.1 0)
    have hi := mul_le_mul_of_nonneg_left hh hQ.le
    unfold Q at hi ⊢
    linarith only [hi,h₇,mul_le_mul_of_nonneg_left hy₆ (mul_pos (hk 8) (hy.1 0)).le,
      mul_pos (mul_pos (hk 8) hR) (hy.1 0)]
  obtain ⟨x,hx,u,hb₀,hu,heq⟩ := oriented hm hy hS h 6
  norm_num [rhs,hu] at heq
  have hrx : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hxR : x 6 ≤ R := by
    linarith only [hrx,hS.nonneg x hx 4,hS.nonneg x hx 5,hS.nonneg x hx 7]
  have hu' : b * (u 0 - M 6) ≤ D := by
    linarith only [ht,mul_le_mul_of_nonneg_left (hb₀ 0).2 hb.le]
  have hov : b * y 0 * u 4 ≤ R * B := by
    linarith only [hv,mul_le_mul_of_nonneg_left (hb₀ 4).2 (mul_pos hb (hy.1 0)).le]
  apply le_of_mul_le_mul_left _ hQ
  have hi := mul_le_mul_of_nonneg_right hkR (add_nonneg hd hB)
  unfold Q at hi ⊢
  linarith only [hi,congrArg (fun t => b * t) heq,
    mul_le_mul_of_nonneg_left hu' (mul_nonneg (hk 8).le (hS.nonneg x hx 6)),
    mul_le_mul_of_nonneg_left hxR (mul_nonneg (hk 8).le hd),
    mul_le_mul_of_nonneg_left hov (hk 8).le,mul_nonneg
      (mul_pos (mul_pos hb (hk 8)) (hy.1 0)).le (h 6).pos]


/-- ATP occupancy improves the donor comparison in two complementary ranges. -/
theorem BalanceRow.branch_control (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7) (hh : y 7 ≤ 0.04 * y 0)
    (ha : k 0 ≤ k 3 + k 4)
    (hf : k 4 ≤ k 0 ∨ 1.25 * cycleRate k m ≤ k 0) (hα : 2 ≤ Sensor.ratio k)
    (hD : 0 < D) (hX : M 0 ≤ D) (hV : E * M 4 ≤ y 4 * D)
    (hY : M 3 ≤ 3 * D) (hY' : 4 * (k 3 + k 4 + m) ≤ k 2 → M 3 ≤ 2.4 * D) :
    M 0 < D ∧ M 2 ≤ 3.4 * D ∧ M 6 ≤ 0.19 * D ∧
      n * M 6 ≤ 0.68 * D ∧ n * (M 0 - M 6) ≤ 3 * D := by
  obtain ⟨hn,h₂,hlarge⟩ := q.cycle_scale hk hm hy hf hα
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hE : 0 < E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hR : 0 < R := by linarith only [hE,hr]
  have h₀ := hy.2 0
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₇
  have hA := add_pos (hk 0) hm
  have hB := mul_pos (hk 1) (hy.1 1)
  have h₁ : (k 0 + m) * y 0 ≤ k 1 * y 1 := by
    linarith only [h₀,h₇,mul_pos hm (hy.1 7)]
  have ha₀ : 3 * y 0 ≤ E := by
    have hi : 2 * y 0 ≤ y 1 + y 2 := by
      apply le_of_mul_le_mul_left _ hA
      linarith only [h₂,h₁]
    linarith only [hi,he,hy.1 1,hy.1 3,hy.1 5,hy.1 7]
  have ha₁ : n * y 0 ≤ E := by
    have hi : n * y 0 ≤ y 1 + y 2 := by
      apply le_of_mul_le_mul_left _ hA
      linarith only [hn,mul_le_mul_of_nonneg_left h₁ q.hn₀.le]
    linarith only [hi,he,hy.1 0,hy.1 1,hy.1 3,hy.1 5,hy.1 7]
  have h₄ : y 4 ≤ 0.76 * R := by linarith only [ht,hp,hy.1 5]
  have hv : 1 * y 0 * M 4 ≤ R * (0.26 * D) := by
    linarith only [hV,mul_le_mul_of_nonneg_right h₄ hD.le,
      mul_le_mul_of_nonneg_right ha₀ (h 4).pos,mul_pos hR hD]
  have hH : M 6 ≤ 0.19 * D := by
    by_contra! hx
    have hi : 1 * (M 0 - M 6) ≤ 0.81 * D := by linarith only [hx,hX]
    have hu := scaled_removal hk hm hy hS h hr hp hh zero_lt_one
      (by linarith only [hD] : 0 ≤ 0.81 * D) hi hv (by linarith only [hD])
    linarith only [hu,hx,hD]
  have hw : (k 0 + m) * (y 1 + y 2) * (M 0 - M 6) ≤ k 1 * y 1 * (M 3 - M 0) := by
    linarith only [nucleotide_full hk hm hy hS h ha,
      mul_nonneg (mul_pos hm (add_pos (hy.1 1) (hy.1 2))).le (h 6).pos]
  have hs : n * (M 0 - M 6) ≤ 3 * D := by
    rcases le_total (M 0) (M 6) with hu|hu
    · linarith only [mul_le_mul_of_nonneg_left hu q.hn₀.le,hD]
    apply le_of_mul_le_mul_left _ hB
    linarith only [hw,mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hu),
      mul_nonneg (mul_pos hA (hy.1 1)).le (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left hY hB.le,mul_nonneg hB.le (h 0).pos]
  have hv' : n * y 0 * M 4 ≤ R * D := by
    linarith only [hV,mul_le_mul_of_nonneg_right h₄ hD.le,
      mul_le_mul_of_nonneg_right ha₁ (h 4).pos,mul_pos hR hD]
  have hh' := scaled_removal hk hm hy hS h hr hp hh q.hn₀
    (by linarith only [hD] : 0 ≤ 3 * D) hs hv' hD.le
  refine ⟨?_,?_,hH,by linarith only [hh'],hs⟩
  · by_contra! hx
    have hi : 0 ≤ M 0 - M 6 := by linarith only [hx,hH,hD]
    have aux {c : ℝ} (hb : c * (k 1 * y 1) ≤ (k 0 + m) * (y 1 + y 2)) :
        c * (M 0 - M 6) ≤ M 3 - M 0 := by
      apply le_of_mul_le_mul_left _ hB
      linarith only [hw,mul_le_mul_of_nonneg_right hb hi]
    rcases le_total (4 * (k 3 + k 4 + m)) (k 2) with hq|hq
    · have hi' := aux (c := 2) h₂
      linarith only [hi',hY' hq,hH,hx,hD]
    have hi' := aux (c := 2.5) (hlarge hq)
    linarith only [hi',hY,hH,hx,hD]
  apply (nucleotide_atp hk hm hy hS h).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos (hy.1 1) (hy.1 2))]
  rcases le_total (4 * (k 3 + k 4 + m)) (k 2) with hq|hq
  · linarith only [mul_le_mul_of_nonneg_left (hY' hq) (hy.1 2).le,
      mul_le_mul_of_nonneg_left hX (hy.1 2).le,mul_pos (hy.1 1) hD]
  have ht₂ := hy.2 2
  norm_num [envz_field] at ht₂
  have hzt : y 2 ≤ 4 * y 1 := by
    apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 3) (hk 4)) hm)
    linarith only [ht₂,mul_le_mul_of_nonneg_right hq (hy.1 1).le]
  linarith only [mul_le_mul_of_nonneg_left hY (hy.1 2).le,
    mul_le_mul_of_nonneg_left hX (hy.1 2).le,mul_le_mul_of_nonneg_right hzt hD.le,
    mul_pos (hy.1 1) hD]

end LeanTheory.CRN.Design.Critical.Driven

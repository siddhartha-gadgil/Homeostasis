/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenTwin

/-! # Two-sided stock bounds from the donor-weighted maximum -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- At the donor-weighted maximum the free regulator floor makes
transfer fast enough to charge all non-ADP sensor at a common rate. -/
theorem low_speed (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y)
    (hu : 20 * (y 3 + y 5) ≤ y 1 + y 2)
    {n b d : ℝ} (hn : 0 < n)
    (hb : b * k 2 - n * k 1 = -0.909 * cycleRate k m)
    (ht : b * (k 3 + k 4 + m) = 0.091 * k 4 + 0.909 * cycleRate k m)
    (hd : 0 < d) (he : d * (k 5 * y 4 + k 6 + k 7 + m) = k 7)
    {x : State} (hx : ∀ i, 0 ≤ x i)
    (hx' : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E)
    (hs : low n b d (velocity k m E R x) = 0) (hr : 0.5 * y 4 ≤ x 4) :
    0.909 * cycleRate k m * (E - (x 0 + x 7)) ≤ n * (k 0 + m) * (x 0 + x 7) := by
  let g := d * (k 5 * y 4)
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₃ h₅
  have hi : (m + g) * (y 3 + y 5) = k 4 * y 2 := by
    unfold g
    linarith only [h₃,h₅,congrArg (fun t => d * t) h₅,congrArg (fun t => t * y 5) he]
  have hf := cycle_positive hk hm
  have hg : 20 * cycleRate k m ≤ m + g := by
    apply le_of_mul_le_mul_right _ (add_pos (hy.1 3) (hy.1 5))
    linarith only [hi,cycle_balance hk hm hy,mul_le_mul_of_nonneg_left hu hf.le]
  norm_num [low,velocity,envz_field] at hs
  have hw : 0.909 * cycleRate k m * (x 1 + x 2) + 0.0455 * (m + g) * (x 3 + x 5) ≤
      n * (k 0 + m) * (x 0 + x 7) := by
    have hgp := mul_pos hd (mul_pos (hk 5) (hy.1 4))
    unfold g
    linarith only [hs,congrArg (fun t => t * x 1) hb,congrArg (fun t => t * x 2) ht,
      congrArg (fun t => t * x 5) he,mul_le_mul_of_nonneg_left hr
        (mul_nonneg (mul_pos hd (hk 5)).le (hx 3)),mul_nonneg hm.le (hx 3),
      mul_nonneg hm.le (hx 5),mul_nonneg hgp.le (hx 5),mul_nonneg (mul_pos hn (hk 0)).le (hx 7)]
  linarith only [hw,congrArg (fun t => cycleRate k m * t) hx',
    mul_le_mul_of_nonneg_right hg (add_nonneg (hx 3) (hx 5)),
    mul_nonneg hf.le (add_nonneg (hx 3) (hx 5))]

/-- The same inequality controls both sides of the ADP partition,
including when one side of the partition is very small. -/
theorem partition_bound (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y)
    (hh : 20 * (y 3 + y 5) ≤ y 1 + y 2) (hl₀ : y 7 ≤ 0.04 * y 0)
    {X : ℝ}
    (hs : 0.909 * cycleRate k m * (E - X) ≤ loadRatio k m * (k 0 + m) * X) :
    0.909 * y 0 ≤ X ∧ E - X ≤ 1.145 * (y 1 + y 2) := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  obtain ⟨hn,_,ht,_⟩ := load_eq hk hm hy
  have hf := cycle_positive hk hm
  have hb : loadRatio k m * (k 0 + m) * y 0 ≤ cycleRate k m * (y 1 + y 2) := by
    linarith only [cycle_balance hk hm hy,ht,mul_pos (mul_pos hn hm) (hy.1 7)]
  constructor
  · by_contra! hx
    have hw : y 1 + y 2 ≤ E - X := by linarith only [he,hx,hy.1 0,hy.1 3,hy.1 5,hy.1 7]
    linarith only [hs,hb,mul_le_mul_of_nonneg_left hw hf.le,
      mul_lt_mul_of_pos_left hx (mul_pos hn (add_pos (hk 0) hm))]
  by_contra! hx
  have hw : X ≤ 1.04 * y 0 := by linarith only [he,hx,hh,hl₀,hy.1 3,hy.1 5,hy.1 7]
  linarith only [hs,hb,mul_lt_mul_of_pos_left hx hf,
    mul_le_mul_of_nonneg_left hw (mul_pos hn (add_pos (hk 0) hm)).le,
    mul_pos hf (add_pos (hy.1 1) (hy.1 2))]

/-- When competition is high, the correction of size at most one sensor
pool translates into a small change of ADP occupancy on the whole core. -/
theorem twin_stock (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hh : 20 * (y 3 + y 5) ≤ y 1 + y 2) (hl₀ : y 7 ≤ 0.04 * y 0)
    (ha : ∀ v ∈ S, v 0 ≤ 1.2 * y 0)
    (hl : loadRatio k m * y 0 ≥ 7 * E) (ho : loadRatio k m * m ≤ k 10)
    {x : State} (hx : x ∈ S) :
    0.766 * y 0 ≤ x 0 + x 7 ∧ E - (x 0 + x 7) ≤ 1.31 * (y 1 + y 2) := by
  let n := loadRatio k m
  let γ := k 4 / (k 3 + k 4 + m)
  let δ := (k 10 - n * m) / (k 9 + k 10 + m)
  let d := k 7 / (k 5 * y 4 + k 6 + k 7 + m)
  let b := γ - 0.909 * (k 4 / (k 2 + k 3 + k 4 + m))
  have hD := add_pos (add_pos (hk 3) (hk 4)) hm
  have hC := add_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) hm
  have hK := add_pos (add_pos (hk 9) (hk 10)) hm
  have hL := add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 4)) (hk 6)) (hk 7)) hm
  obtain ⟨hn,h₁,_,_⟩ := load_eq hk hm hy
  change n * k 1 = γ * k 2 at h₁
  change 0 < n at hn
  have hg : γ * (k 3 + k 4 + m) = k 4 := div_mul_cancel₀ _ hD.ne'
  have hg' : γ ≤ 1 := (div_le_one hD).mpr (by linarith only [hk 3,hm])
  have hd : 0 < d := div_pos (hk 7) hL
  have hd' : d ≤ 1 := (div_le_one hL).mpr (by linarith only [mul_pos (hk 5) (hy.1 4),hk 6,hm])
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr ho) hK.le
  have hδ' : δ ≤ 1 := (div_le_one hK).mpr (by linarith only [hk 9,hm,mul_pos hn hm])
  have hδe : δ * (k 9 + k 10 + m) = k 10 - n * m := div_mul_cancel₀ _ hK.ne'
  have hq := div_pos (hk 4) hC
  have hb : 0 ≤ b := by
    have hv : k 4 / (k 2 + k 3 + k 4 + m) ≤ γ :=
      div_le_div_of_nonneg_left (hk 4).le hD (by linarith only [hk 2])
    unfold b
    linarith only [hv,hq]
  have hb' : b ≤ γ := by unfold b; linarith only [hq]
  have hf : k 4 / (k 2 + k 3 + k 4 + m) * k 2 = cycleRate k m := by
    unfold cycleRate
    rw [div_mul_eq_mul_div,mul_comm (k 4)]
  have h₂ : b * k 2 - n * k 1 = -0.909 * cycleRate k m := by
    unfold b
    linarith only [hf,h₁]
  have h₃ : b * (k 3 + k 4 + m) = 0.091 * k 4 + 0.909 * cycleRate k m := by
    unfold b
    linarith only [hf,hg,div_mul_cancel₀ (k 4) hC.ne']
  obtain ⟨w,hw,hmax,hs,hmin⟩ := twin_peak hm hE hy hS hr hp ha h₁ hg hδe
    (mul_nonneg hδ (hk 8).le) hδ hδ' hb hb' hg' hd.le hd' hx
  have ew : w 0 + w 1 + w 2 + w 3 + w 5 + w 7 = E := congrFun (hS.totals w hw) 0
  have h₄ := low_speed hk hm hy hh hn h₂ h₃ hd
    (div_mul_cancel₀ _ hL.ne') (hS.nonneg w hw) ew hs hmin
  obtain ⟨hw₀,hw₁⟩ := partition_bound hk hm hy hh hl₀ h₄
  have nx := hS.nonneg x hx
  have nw := hS.nonneg w hw
  have hi : n * ((w 0 + w 7) - (x 0 + x 7)) ≤ E - (w 0 + w 7) := by
    unfold low at hmax
    linarith only [hmax,ew,nx 3,nw 1,nw 3,nw 5,mul_nonneg hd.le (nw 5),
      mul_le_mul_of_nonneg_right hd' (nx 5),mul_nonneg hb (nx 2),
      mul_le_mul_of_nonneg_right (hb'.trans hg') (nw 2)]
  have en : 7 ≤ n := by
    have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
      congrFun (equilibrium_totals hm y hy.2) 0
    have h₀ : y 0 ≤ E := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    apply le_of_mul_le_mul_right _ hE
    change n * y 0 ≥ 7 * E at hl
    linarith only [hl,mul_le_mul_of_nonneg_left h₀ hn.le]
  constructor
  · apply le_of_mul_le_mul_left _ hn
    change n * y 0 ≥ 7 * E at hl
    linarith only [hl,hi,mul_le_mul_of_nonneg_left hw₀ hn.le,nw 0,nw 7,hE]
  by_contra! hbad
  linarith only [hi,hw₁,hbad,hy.1 1,hy.1 2,mul_le_mul_of_nonneg_right en
    (show 0 ≤ w 0 + w 7 - (x 0 + x 7) by linarith only [hw₁,hbad,hy.1 1,hy.1 2])]

end LeanTheory.CRN.Design.Critical.Driven

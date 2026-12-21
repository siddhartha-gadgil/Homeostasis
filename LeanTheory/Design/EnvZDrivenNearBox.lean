/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenNearReserve

/-! # Sharing the sensor budget between removal and transfer -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}

namespace Near

/-- Numerical consequences of abundance, output range and occupancy. -/
structure Band (y : State) (R : ℝ) : Prop where
  d : 0 < outside y
  p : 0 < productPool y
  budget : outside y + y 7 ≤ 0.06 * y 0
  da : outside y ≤ 0.06 * y 0
  ha : y 7 ≤ 0.06 * y 0
  ar : 35 * y 0 ≤ R
  pr : 0.24 * R ≤ productPool y
  free : productPool y + 5 * outside y ≤ 0.45 * y 4
  half : 0.5 * productPool y + 5 * outside y ≤ 0.23 * y 4
  fraction : 0.99 * productPool y ≤ y 6

theorem band_of (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hl : 0.24 * R ≤ y 6 + y 7) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ha : E ≤ 1.06 * y 0) : Band y R := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  constructor <;> (try simp only [outside,productPool]) <;>
    linarith only [he,ht,hr,hl,hp,ha,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]

/-- Four peak comparisons used in the simultaneous estimate. -/
structure Errors (y : State) (M : Filters.Index → ℝ) (B : ℝ) : Prop where
  x : M 0 ≤ 0.68 * outside y * B
  v : M 4 ≤ productPool y * B
  c : M 5 ≤ 5 * outside y * B
  h : M 6 ≤ 1.25 * y 7 * B

theorem Errors.regulator (e : Errors y M B) (b : Band y R) (hB : 0 < B)
    (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    {x : State} (hx : x ∈ S) : |x 4 - y 4| ≤ 0.45 * y 4 * B := by
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have ht' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have he : x 4 - y 4 = -(obs y 4 x + obs y 5 x) := by
    norm_num [obs,Filters.read]
    linarith only [ht,ht']
  rw [he,abs_neg]
  apply (abs_add_le _ _).trans
  linarith only [(h 4).bound x hx,(h 5).bound x hx,e.v,e.c,mul_le_mul_of_nonneg_right b.free hB.le]

theorem Errors.donor (e : Errors y M B) (b : Band y R) (hB : 0 < B)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hp : ∀ x ∈ S, x 3 ≤ 1.9 * outside y) :
    M 3 ≤ 3 * (outside y * B) ∧ M 5 ≤ 4 * (outside y * B) ∧ M 2 ≤ 4 * (outside y * B) := by
  apply parallel_stock hk hm hy hS h hp (fun _ hx => e.regulator b hB hm hy hS h hx)
  · linarith only [e.x,mul_pos b.d hB]
  rw [div_le_iff₀ (hy.1 4)]
  linarith only [mul_pos (mul_pos b.d hB) (hy.1 4)]

theorem Errors.removal (e : Errors y M B) (b : Band y R) (hB : 0 < B)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i)) :
    M 6 < 1.25 * y 7 * B := by
  obtain ⟨x,hx,u,hb,hi,he⟩ := oriented hm hy hS h 6
  norm_num [rhs,hi] at he
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hr : x 6 ≤ R := by
    linarith only [ht,hS.nonneg x hx 4,hS.nonneg x hx 5,hS.nonneg x hx 7]
  have h₀ : u 0 - M 6 ≤ 0.041 * y 0 * B := by
    linarith only [(hb 0).2,e.x,(h 6).pos,mul_pos (hy.1 0) hB,mul_le_mul_of_nonneg_right b.da hB.le]
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hK := add_pos (add_pos (hk 9) (hk 10)) hm
  have hlow : 0.99 * productPool y ≤ y 6 := b.fraction
  have h₁ : k 8 * (y 0 * B) * (productPool y + 0.041 * R) <
      (k 9 + k 10 + m) * (1.25 * y 7 * B) := by
    have h₂ : productPool y + 0.041 * R < 1.25 * y 6 := by
      linarith only [hlow,b.pr,b.p]
    linarith only [mul_lt_mul_of_pos_left h₂ (mul_pos (hk 8) (mul_pos (hy.1 0) hB)),
      congrArg (fun t => t * B) h₇,mul_pos (mul_pos hK hB) (hy.1 7)]
  apply lt_of_mul_lt_mul_left _ hK.le
  linarith only [he,h₁,mul_le_mul_of_nonneg_left h₀ (mul_nonneg (hk 8).le (hS.nonneg x hx 6)),
    mul_le_mul_of_nonneg_right hr (mul_pos (hk 8) (mul_pos (hy.1 0) hB)).le,
    mul_le_mul_of_nonneg_left ((hb 4).2.trans e.v) (mul_pos (hk 8) (hy.1 0)).le,
    mul_nonneg (mul_pos (hk 8) (hy.1 0)).le (h 6).pos]

theorem Errors.stock (e : Errors y M B) (b : Band y R) (hB : 0 < B)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hp : ∀ x ∈ S, x 3 * |x 4 - y 4| ≤ (0.604 * outside y * B) * y 4) :
    M 0 < 0.68 * outside y * B := by
  have hd := b.d
  have ha : M 0 + M 6 ≤ (0.075 * B) * y 0 := by
    linarith only [e.x,e.h,mul_le_mul_of_nonneg_right b.budget hB.le,mul_pos b.d hB]
  have hi := Passage.absolute hk hm hy hS h (by positivity) (by positivity) ha hp
  linarith only [hi,mul_pos hd hB]

/-- The maximal removal complex controls the minimum free ADP-bound sensor. -/
theorem Band.lower (b : Band y R) (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (ha : E ≤ 1.06 * y 0) (hG : ∀ u ∈ S, outside u ≤ 1.34 * outside y)
    {x : State} (hx : x ∈ S) :
    y 0 - 0.34 * outside y - 3.5 * y 7 ≤ x 0 ∧ x 0 ≤ 1.06 * y 0 := by
  obtain ⟨u,hu,hi,hs⟩ := peak_linear hS hx (fun u => u 7) (by fun_prop)
    (fun _ _ h => hasDerivAt_pi.mp h 7)
  have eu : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals u hu) 0
  have ru : u 4 + u 5 + u 6 + u 7 = R := congrFun (hS.totals u hu) 1
  have h₀ : u 0 ≤ 1.06 * y 0 := by
    linarith only [eu,ha,hS.nonneg u hu 1,hS.nonneg u hu 2,hS.nonneg u hu 3,
      hS.nonneg u hu 5,hS.nonneg u hu 7]
  have h₆ : 1.06 * u 6 ≤ 4.5 * y 6 := by
    linarith only [ru,b.pr,b.fraction,b.p,hS.nonneg u hu 4,hS.nonneg u hu 5,hS.nonneg u hu 7]
  have h₇ := hy.2 7
  norm_num [velocity,envz_field] at hs h₇
  have hh : u 7 ≤ 4.5 * y 7 := by
    apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
    linarith only [hs,h₇,mul_le_mul_of_nonneg_left h₀ (mul_nonneg (hk 8).le (hS.nonneg u hu 6)),
      mul_le_mul_of_nonneg_left h₆ (mul_pos (hk 8) (hy.1 0)).le]
  have ex : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have ey : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hx' := hG x hx
  unfold outside at hx' ⊢
  constructor <;> linarith only [ex,ey,hi,hh,hx',ha,hS.nonneg x hx 1,hS.nonneg x hx 2,
    hS.nonneg x hx 3,hS.nonneg x hx 5,hS.nonneg x hx 7]

end Near

end LeanTheory.CRN.Design.Critical.Driven

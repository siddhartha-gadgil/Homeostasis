/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenMixedReturn

/-! # Errors at intermediate nucleotide competition -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
  {v : ℝ}

/-- Relative radii for the two ranges of productive competition. -/
structure Tight (y : State) (M : Filters.Index → ℝ) (B v : ℝ) : Prop where
  x : M 0 ≤ outside y * B
  out : M 4 ≤ v * productPool y * B
  c : M 5 ≤ 5 * outside y * B
  h : M 6 ≤ 0.001 * y 0 * B

structure Small (y : State) (R : ℝ) : Prop extends Band y R where
  dx : outside y ≤ 0.0005 * y 0
  hx : y 7 ≤ 0.0005 * y 0
  rx : 0.008 * productPool y + 5 * outside y ≤ 0.0037 * y 4

theorem small_of (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hl : 0.24 * R ≤ y 6 + y 7) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ha : E ≤ 1.0005 * y 0) : Small y R := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  refine ⟨band_of hm hy hr hl hp (by linarith only [ha,hy.1 0]),?_,?_,?_⟩
  all_goals try simp only [outside,productPool]
  all_goals linarith only [he,ht,hr,hl,hp,ha,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]

theorem Tight.regulator (e : Tight y M B v) (hB : 0 < B)
    (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    {a : ℝ} (ha : v * productPool y + 5 * outside y ≤ a * y 4)
    {x : State} (hx : x ∈ S) : |x 4 - y 4| ≤ a * y 4 * B := by
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have ht' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have he : x 4 - y 4 = -(obs y 4 x + obs y 5 x) := by
    norm_num [obs,Filters.read]
    linarith only [ht,ht']
  rw [he,abs_neg]
  apply (abs_add_le _ _).trans
  linarith only [(h 4).bound x hx,(h 5).bound x hx,e.out,e.c,mul_le_mul_of_nonneg_right ha hB.le]

theorem Small.medium (b : Small y R) (hv : v ≤ 0.09) :
    v * productPool y + 5 * outside y ≤ 0.041 * y 4 := by
  linarith only [b.p,b.rx,mul_le_mul_of_nonneg_right hv b.p.le,b.d,b.free,b.ar,b.pr,b.dx]

theorem Tight.donor (e : Tight y M B v) (b : Small y R) (hB : 0 < B)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hp : ∀ x ∈ S, x 3 ≤ 2.2 * outside y) (hv : v ≤ 0.09) :
    M 3 ≤ 3 * (outside y * B) ∧ M 5 ≤ 4 * (outside y * B) ∧ M 2 ≤ 4 * (outside y * B) := by
  apply parallel_stock hk hm hy hS h hp
    (fun _ hx => e.regulator hB hm hy hS h (b.medium hv) hx) e.x
  rw [div_le_iff₀ (hy.1 4)]
  linarith only [mul_pos (mul_pos b.d hB) (hy.1 4)]

theorem Tight.removal (e : Tight y M B v) (b : Small y R) (hB : 0 < B)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hv : v ≤ 0.09) (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i)) :
    M 6 < 0.001 * y 0 * B := by
  obtain ⟨x,hx,u,hb,hi,he⟩ := oriented hm hy hS h 6
  norm_num [rhs,hi] at he
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hr : x 6 ≤ R := by
    linarith only [ht,hS.nonneg x hx 4,hS.nonneg x hx 5,hS.nonneg x hx 7]
  have h₀ : u 0 - M 6 ≤ 0.0005 * y 0 * B := by
    linarith only [(hb 0).2,e.x,(h 6).pos,mul_le_mul_of_nonneg_right b.dx hB.le]
  have ev : M 4 ≤ productPool y * B := by
    linarith only [e.out,mul_le_mul_of_nonneg_right hv (mul_pos b.p hB).le,mul_pos b.p hB]
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hK := add_pos (add_pos (hk 9) (hk 10)) hm
  have hlow : 0.99 * productPool y ≤ y 6 := b.fraction
  have h₁ : k 8 * (y 0 * B) * (productPool y + 0.0005 * R) <
      (k 9 + k 10 + m) * (0.001 * y 0 * B) := by
    have h₂ : productPool y + 0.0005 * R < 2 * y 6 := by
      linarith only [hlow,b.pr,b.p]
    linarith only [mul_lt_mul_of_pos_left h₂ (mul_pos (hk 8) (mul_pos (hy.1 0) hB)),
      congrArg (fun t => t * B) h₇,mul_le_mul_of_nonneg_left b.hx (mul_pos hK hB).le]
  apply lt_of_mul_lt_mul_left _ hK.le
  linarith only [he,h₁,mul_le_mul_of_nonneg_left h₀ (mul_nonneg (hk 8).le (hS.nonneg x hx 6)),
    mul_le_mul_of_nonneg_right hr (mul_pos (hk 8) (mul_pos (hy.1 0) hB)).le,
    mul_le_mul_of_nonneg_left ((hb 4).2.trans ev) (mul_pos (hk 8) (hy.1 0)).le,
    mul_nonneg (mul_pos (hk 8) (hy.1 0)).le (h 6).pos]

theorem Mix.slow_stock
    (q : Mix k m y n γ θ j l w β)
    (e : Tight y M B 0.008) (b : Small y R) (hB : 0 < B)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hp : ∀ x ∈ S, x 3 ≤ 2.2 * outside y) (hn : 0 < n) (hn' : n ≤ 25) :
    M 0 < outside y * B := by
  have hi := q.return_gain hk hm hy hS h hn hp
    (fun _ hx => e.regulator hB hm hy hS h b.rx hx)
  rw [show 2.2 * outside y * (0.0037 * y 4 * B) / y 4 = 0.00814 * outside y * B by
    rw [div_eq_iff (hy.1 4).ne']; ring] at hi
  have hd : y 3 + y 5 ≤ outside y := by unfold outside; linarith only [hy.1 1,hy.1 2]
  have hl : M 0 + M 6 ≤ 0.0015 * y 0 * B := by
    linarith only [e.x,e.h,mul_le_mul_of_nonneg_right b.dx hB.le]
  have hu : M 3 ≤ 0.42 * outside y * B := by
    apply le_of_mul_le_mul_left _ (hy.1 0)
    have h₀ := mul_pos (hy.1 0) (mul_pos b.d hB)
    linarith only [hi,mul_le_mul_of_nonneg_right hn' h₀.le,h₀,
      mul_le_mul hd hl (add_nonneg (h 0).pos (h 6).pos) b.d.le]
  have ht := attenuate hk hm hy hS h
  have hs : y 1 + y 2 ≤ outside y := by unfold outside; linarith only [hy.1 3,hy.1 5]
  by_contra! hbad
  linarith only [ht,mul_le_mul_of_nonneg_left hu (hy.1 0).le,
    mul_le_mul_of_nonneg_left hbad (hy.1 0).le,
    mul_le_mul hs e.h (h 6).pos b.d.le,
    mul_nonneg (add_pos (hy.1 1) (hy.1 2)).le
      (show 0 ≤ M 0 - 2 * M 3 by linarith only [hu,hbad,mul_pos b.d hB]),
    mul_pos (hy.1 0) (mul_pos b.d hB)]

end LeanTheory.CRN.Design.Critical.Driven

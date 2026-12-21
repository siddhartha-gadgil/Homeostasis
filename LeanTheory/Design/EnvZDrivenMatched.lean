/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenResidenceFamily

/-! # Matching the ADP term at equilibrium -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}

/-- The high observable leaves just a nonnegative ATP supply term
after matching its ADP coefficient at the stationary output. -/
structure Matched (k : Fin 11 → ℝ) (m : ℝ) (y : State) (n γ δ f : ℝ) : Prop where
  hn : 0 < n
  hg : 0 ≤ γ
  g1 : γ ≤ 1
  hd : 0 ≤ δ
  d1 : δ ≤ 1
  hf : 0 ≤ f
  capture : n * k 1 = γ * k 2
  drain : f * y 2 = m * (y 3 + y 5 + y 6 + y 7)
  drift : ∀ E R x, high n γ δ (velocity k m E R x) =
    f * x 2 - δ * k 8 * x 0 * (x 6 - y 6) - m * (x 3 + x 5 + x 6 + x 7)

/-- Positive growth gives a positive residual ATP coefficient. -/
theorem matched_exists (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) :
    ∃ n γ δ f, Matched k m y n γ δ f := by
  let n := k 10 * y 7 / (k 1 * y 1)
  let γ := n * k 1 / k 2
  let δ := n * (k 0 + m) / (k 8 * y 6)
  let f := k 4 - γ * (k 3 + k 4 + m)
  have hn : 0 < n := div_pos (mul_pos (hk 10) (hy.1 7)) (mul_pos (hk 1) (hy.1 1))
  have hg : 0 < γ := div_pos (mul_pos hn (hk 1)) (hk 2)
  have hd : 0 < δ := div_pos (mul_pos hn (add_pos (hk 0) hm)) (mul_pos (hk 8) (hy.1 6))
  have hc : n * k 1 = γ * k 2 := (div_mul_cancel₀ _ (hk 2).ne').symm
  have ha : δ * (k 8 * y 6) = n * (k 0 + m) :=
    div_mul_cancel₀ _ (mul_pos (hk 8) (hy.1 6)).ne'
  have hb : n * (k 1 * y 1) = k 10 * y 7 :=
    div_mul_cancel₀ _ (mul_pos (hk 1) (hy.1 1)).ne'
  have h₀ := hy.2 0
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₇
  have he : δ * (k 9 + k 10 + m) = k 10 - n * m := by
    apply mul_right_cancel₀ (hy.1 7).ne'
    linarith only [hb,congrArg (fun t => t * y 0) ha,congrArg (fun t => n * t) h₀,
      congrArg (fun t => n * t) h₇,congrArg (fun t => δ * t) h₇]
  have hs (E R : ℝ) (x : State) : high n γ δ (velocity k m E R x) =
      f * x 2 - δ * k 8 * x 0 * (x 6 - y 6) - m * (x 3 + x 5 + x 6 + x 7) := by
    norm_num [high,velocity,envz_field,f]
    linarith only [congrArg (fun t => t * x 0) ha,congrArg (fun t => t * x 1) hc,
      congrArg (fun t => t * x 7) he]
  have ht := hs E R y
  rw [show velocity k m E R y = 0 from funext hy.2,show high n γ δ 0 = 0 by simp [high]] at ht
  have hf : f * y 2 = m * (y 3 + y 5 + y 6 + y 7) := by linarith only [ht]
  have hp : 0 ≤ f := nonneg_of_mul_nonneg_left (hf.ge.trans' (mul_pos hm
    (add_pos (add_pos (add_pos (hy.1 3) (hy.1 5)) (hy.1 6)) (hy.1 7))).le) (hy.1 2)
  refine ⟨n,γ,δ,f,hn,hg.le,?_,hd.le,?_,hp,hc,hf,hs⟩
  · apply le_of_mul_le_mul_right _ (hk 4)
    unfold f at hp
    linarith only [hp,mul_pos hg (hk 3),mul_pos hg hm]
  apply le_of_mul_le_mul_right _ (add_pos (add_pos (hk 9) (hk 10)) hm)
  linarith only [he,mul_pos hn hm,hk 9,hm]


variable {δ f : ℝ}

/-- Matching leaves the catalytic term with a favorable sign even
if the instantaneous ADP concentration is far below its steady value. -/
theorem Matched.output_bound (q : Matched k m y n γ δ f)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hB : 0 < B) (hp : 8 * (y 1 + y 2) ≤ y 6 + y 7)
    (hd : 99 * (y 3 + y 5) ≤ y 1 + y 2)
    (hY : M 3 ≤ (y 3 + y 5) * B)
    (hT : M 2 ≤ 0.19 * y 2 * B)
    (hH : M 6 ≤ 0.04 * (y 1 + y 2) * B)
    (hX : n * M 0 ≤ 0.07 * (y 1 + y 2) * B) :
    2.1 * M 4 < (y 6 + y 7) * B := by
  have hn := q.hn
  have hδ := q.hd
  have hδ' := q.d1
  obtain ⟨x,hx,hx'⟩ := (h 4).attained
  obtain ⟨u,hu,hu',hs⟩ := test_linear hS hx y (high n γ δ) (by unfold high; fun_prop) (by
    intro g z h
    have h' := hasDerivAt_pi.mp h
    exact ((((((h' 3).add (h' 5)).add (h' 6)).add (h' 7)).add
      ((h' 2).const_mul γ)).sub (((h' 0).add (h' 7)).const_mul n)).sub ((h' 7).const_mul δ))
  have hg := q.hg
  have corr (z) (hz : z ∈ S) :
      |high n γ δ z - high n γ δ y - obs y 4 z| ≤ M 3 + M 2 + M 6 + n * M 0 := by
    have aux {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (i : Filters.Index) :
        -M i ≤ a * obs y i z ∧ a * obs y i z ≤ M i := by
      rw [← abs_le,abs_mul,abs_of_nonneg ha]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans ((h i).bound z hz)
    have h₁ := aux hg q.g1 2
    have h₂ := aux hδ hδ' 6
    have h₃ := abs_le.mp ((h 3).bound z hz)
    have h₀ := abs_le.mp ((h 0).bound z hz)
    norm_num [high,obs,Filters.read] at h₀ h₁ h₂ h₃ ⊢
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,
      mul_le_mul_of_nonneg_left h₀.1 hn.le,mul_le_mul_of_nonneg_left h₀.2 hn.le]
  by_contra! hv
  have hi : 0.30 * (y 6 + y 7) * B ≤ |obs y 4 u| := by
    have ax := abs_sub (high n γ δ x - high n γ δ y)
      (high n γ δ x - high n γ δ y - obs y 4 x)
    rw [sub_sub_cancel,hx'] at ax
    have au := abs_add_le (high n γ δ u - high n γ δ y - obs y 4 u) (obs y 4 u)
    rw [sub_add_cancel] at au
    linarith only [ax,au,hu',hv,corr x hx,corr u hu,hY,hT,hH,hX,
      mul_le_mul_of_nonneg_right hp hB.le,mul_le_mul_of_nonneg_right hd hB.le,
      mul_pos (hy.1 1) hB,mul_pos (hy.1 2) hB]
  obtain ⟨s,hs₀,hs₁⟩ : ∃ s : ℝ, |s| = 1 ∧ s * obs y 4 u = |obs y 4 u| := by
    rcases le_total 0 (obs y 4 u) with h'|h'
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h']⟩
    exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos h']⟩
  rw [← hs₁] at hi
  have low (i : Filters.Index) : -(M i) ≤ s * obs y i u := by
    apply (abs_le.mp _).1
    rw [abs_mul,hs₀,one_mul]
    exact (h i).bound u hu
  have hh : s * obs y 6 u ≤ M 6 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,hs₀,one_mul]
    exact (h 6).bound u hu
  have ht : s * obs y 2 u ≤ M 2 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,hs₀,one_mul]
    exact (h 2).bound u hu
  have hy₀ : 0 ≤ s * (u 6 - y 6) := by
    norm_num [obs,Filters.read] at hi hh
    linarith only [hi,hh,hH,mul_le_mul_of_nonneg_right hp hB.le,
      mul_pos (hy.1 1) hB,mul_pos (hy.1 2) hB]
  have hf : 0.19 * (y 3 + y 5 + y 6 + y 7) * B <
      s * (obs y 3 u + obs y 4 u) := by
    linarith only [low 3,hi,hY,mul_le_mul_of_nonneg_right hp hB.le,
      mul_le_mul_of_nonneg_right hd hB.le,mul_pos (hy.1 1) hB,mul_pos (hy.1 2) hB]
  rw [q.drift] at hs
  norm_num [obs,Filters.read] at hf ht
  linarith only [congrArg (fun t => s * t) hs,congrArg (fun t => s * t) q.drain,
    mul_lt_mul_of_pos_left hf hm,mul_le_mul_of_nonneg_left (ht.trans hT) q.hf,
    congrArg (fun t => t * B) q.drain,
    mul_nonneg (mul_nonneg (mul_nonneg q.hd (hk 8).le) (hS.nonneg u hu 0)) hy₀]

/-- At a complex peak only the excess over the complex displacement
needs to be bounded. The scale can include the output weight. -/
theorem matched_complex (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hB : 0 < B) (hi : 7 * R * y 7 ≤ y 0 * y 6)
    (ho : y 7 ≤ 0.018 * y 0)
    (hV : 2.1 * M 4 ≤ (y 6 + y 7) * B)
    (hl : 0 < l) (ha : l * y 0 ≤ 2 * (y 1 + y 2))
    (hx₀ : l * (M 0 - M 6) ≤ 0.03 * (y 1 + y 2) * B) :
    l * M 6 < 0.04 * (y 1 + y 2) * B := by
  let Q := k 9 + k 10 + m
  have hQ : 0 < Q := add_pos (add_pos (hk 9) (hk 10)) hm
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hR : 7 * k 8 * R ≤ Q := by
    apply le_of_mul_le_mul_right _ (hy.1 7)
    unfold Q
    linarith only [h₇,mul_le_mul_of_nonneg_left hi (hk 8).le]
  have hk₀ : k 8 * y 0 * (y 6 + y 7) = (Q + k 8 * y 0) * y 7 := by
    unfold Q
    linarith only [h₇]
  obtain ⟨x,hx,u,hb,hu,he⟩ := oriented hm hy hS h 6
  norm_num [rhs,hu] at he
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hr : x 6 ≤ R := by linarith only [ht,hS.nonneg x hx 4,hS.nonneg x hx 5,hS.nonneg x hx 7]
  have hs := mul_pos (add_pos (hy.1 1) (hy.1 2)) hB
  have hq := add_pos hQ (mul_pos (hk 8) (hy.1 0))
  have hc : k 8 * x 6 * (l * (u 0 - M 6)) ≤
      0.005 * (Q + k 8 * y 0) * (y 1 + y 2) * B := by
    have hu' : l * (u 0 - M 6) ≤ 0.03 * (y 1 + y 2) * B := by
      linarith only [hx₀,mul_le_mul_of_nonneg_left (hb 0).2 hl.le]
    linarith only [mul_le_mul_of_nonneg_left hu' (mul_nonneg (hk 8).le (hS.nonneg x hx 6)),
      mul_le_mul_of_nonneg_right hR hs.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (hk 8).le) hs.le,
      mul_pos hQ hs,mul_pos (mul_pos (hk 8) (hy.1 0)) hs]
  have hm₀ : l * y 7 ≤ 0.036 * (y 1 + y 2) := by
    linarith only [mul_le_mul_of_nonneg_left ho hl.le,ha]
  have hv : 2.1 * l * k 8 * y 0 * u 4 ≤
      0.036 * (Q + k 8 * y 0) * (y 1 + y 2) * B := by
    have hv' : 2.1 * u 4 ≤ (y 6 + y 7) * B := by linarith only [hV,(hb 4).2]
    linarith only [mul_le_mul_of_nonneg_left hv' (mul_pos (mul_pos hl (hk 8)) (hy.1 0)).le,
      congrArg (fun t => l * t * B) hk₀,mul_le_mul_of_nonneg_left hm₀ (mul_pos hq hB).le]
  apply lt_of_mul_lt_mul_left _ hq.le
  unfold Q at *
  linarith only [hv,hc,congrArg (fun t => l * t) he,mul_pos hq hs]

end LeanTheory.CRN.Design.Critical.Driven

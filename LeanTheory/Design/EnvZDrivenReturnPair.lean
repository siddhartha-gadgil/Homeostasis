/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenReturnGain

/-! # Two donor readings with a common peak bound -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}



/-- A variable transfer coefficient leaves a signed complex residual. -/
theorem BalanceRow.return_drift (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hy : Growth.PositiveSteady k m E R y)
    {b p : ℝ} (hb : b * k 4 = γ * (k 3 + k 4 - k 0)) (x : State) :
    exitRow n γ p b (velocity k m E R x) =
      -(k 0 + m) * (exitRow n γ p b x - exitRow n γ p b y) +
      b * ((k 0 - p * (k 5 * y 4)) * obs y 3 x -
        (k 7 - p * (k 5 * y 4 + k 6 + k 7 + m - (k 0 + m))) * obs y 5 x -
        p * k 5 * x 3 * (x 4 - y 4)) -
      n * k 0 * obs y 6 x := by
  have h₀ := hy.2 0
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₂ h₃ h₅ h₇
  norm_num [exitRow,velocity,envz_field,obs,Filters.read]
  linarith only [congrArg (fun t => n*t) h₀,congrArg (fun t => n*t) h₇,
    congrArg (fun t => γ*t) h₂,congrArg (fun t => b*t) h₃,congrArg (fun t => b*(1-p)*t) h₅,
    congrArg (fun t => (x 1-y 1)*t) q.hn,congrArg (fun t => (x 2-y 2)*t) hb]



/-- A uniform interval for a tilted reading also bounds the untilted
reading because the latter tracks the former with positive gain. -/
theorem BalanceRow.return_pair (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hY : M 3 ≤ 2 * D) {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b)
    (hbe : b * k 4 = γ * (k 3 + k 4 - k 0))
    (hc : ∀ u ∈ S, |exitRow n γ p b u - exitRow n γ p b y| ≤ b * (2 * D) + n * M 6)
    {x : State} (hx : x ∈ S) :
    |exitRow n γ 0 b x - exitRow n γ 0 b y| ≤ b * (2 * D) + n * M 6 := by
  obtain ⟨u,hu,hu',hs⟩ := test_linear hS hx y (exitRow n γ 0 b)
    (by unfold exitRow; fun_prop) (by
      intro p v h'
      have hi := hasDerivAt_pi.mp h'
      exact (((hi 2).const_mul γ).sub (((hi 0).add (hi 7)).const_mul n)).add
        ((((hi 3).add (hi 5)).sub ((hi 5).const_mul 0)).const_mul b))
  rw [q.return_drift hy hbe] at hs
  let L := p * (k 0 + m) + k 7
  have hL : 0 < L := add_pos (mul_pos hp (add_pos (hk 0) hm)) (hk 7)
  have he : L * (exitRow n γ 0 b u - exitRow n γ 0 b y) =
      k 7 * (exitRow n γ p b u - exitRow n γ p b y) +
      p * b * k 0 * obs y 3 u - p * n * k 0 * obs y 6 u := by
    norm_num [exitRow,obs,Filters.read,L] at hs ⊢
    linarith only [congrArg (fun t => p*t) hs]
  apply hu'.trans
  apply le_of_mul_le_mul_left _ hL
  rw [← abs_of_pos hL,← abs_mul,he,abs_of_pos hL]
  apply ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
  have hpb := mul_nonneg (mul_nonneg hp.le hb) (hk 0).le
  have hpn := mul_pos (mul_pos hp q.hn₀) (hk 0)
  rw [abs_mul,abs_of_pos (hk 7),abs_mul (p*b*k 0),abs_of_nonneg hpb,
    abs_mul (p*n*k 0),abs_of_pos hpn]
  unfold L
  linarith only [mul_le_mul_of_nonneg_left (hc u hu) (hk 7).le,
    mul_le_mul_of_nonneg_left (((h 3).bound u hu).trans hY) hpb,
    mul_le_mul_of_nonneg_left ((h 6).bound u hu) hpn.le,
    mul_nonneg (mul_nonneg (mul_pos hp hm).le hb) (show 0 ≤ D by linarith only [(h 3).pos,hY]),
    mul_nonneg (mul_pos (mul_pos hp hm) q.hn₀).le (h 6).pos]


/-- Joint peak estimate when the effective donor rate and ADP
release are comparable. -/
theorem BalanceRow.return_cost (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hp : ∀ x ∈ S, x 3 ≤ E) {V : ℝ} (hv : ∀ x ∈ S, |x 4 - y 4| ≤ V)
    (hW : E * V / y 4 ≤ D) (hY : M 3 ≤ 2 * D)
    (ha : k 0 ≤ k 3 + k 4)
    (hg : 0.4 * k 0 ≤ donorExit k m (y 4)) (hg' : donorExit k m (y 4) ≤ k 0)
    {x : State} (hx : x ∈ S) :
    |obs y 3 x + (γ * obs y 2 x - n * obs y 0 x)| ≤ 2 * D + n * M 6 := by
  let b := γ * (k 3 + k 4 - k 0) / k 4
  let L := k 0 + m
  have hL : 0 < L := add_pos (hk 0) hm
  have hD : 0 ≤ D := by linarith only [hY,(h 3).pos]
  have hγ := q.hl.trans q.lg
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hγ (sub_nonneg.mpr ha)) (hk 4).le
  have hb' : b ≤ 1 := by
    apply (div_le_one (hk 4)).mpr
    linarith only [q.hg,mul_nonneg hγ (hk 0).le,mul_nonneg hγ hm.le]
  have hbe : b * k 4 = γ * (k 3 + k 4 - k 0) := div_mul_cancel₀ _ (hk 4).ne'
  let K := k 5 * y 4 + k 6 + k 7 + m
  let g := donorExit k m (y 4)
  have ht := mul_pos (hk 5) (hy.1 4)
  have hK : 0 < K := add_pos (add_pos (add_pos ht (hk 6)) (hk 7)) hm
  have hge : g * K = k 7 * (k 5 * y 4) := div_mul_cancel₀ _ hK.ne'
  have hq : 4 * g ≤ K := by
    apply le_of_mul_le_mul_right _ hK
    have hi : k 5 * y 4 + k 7 ≤ K := by unfold K; linarith only [hk 6,hm]
    linarith only [hge,sq_nonneg (k 5 * y 4 - k 7),mul_self_le_mul_self (add_pos ht (hk 7)).le hi]
  obtain ⟨p,hp₀,hp₁,hp₂,hp₃⟩ := return_weight (hk 0) hm ht (hk 7) hK hge hq hg hg'
  let r := k 7 - p * (K-L)
  let G := p * (k 5 * y 4)
  have hC : r * M 5 ≤ (G + 2*m) * D := by
    have hi : k 7 * M 5 ≤ g * (M 3 + E * V / y 4) := (free_input hk hm hy hS h hp hv).1
    have hg₀ : 0 < g := div_pos (mul_pos (hk 7) ht) hK
    have h₁ : K * M 5 ≤ 3 * (k 5 * y 4) * D := by
      apply le_of_mul_le_mul_left _ (hk 7)
      have hh : k 7 * M 5 ≤ g * (3 * D) := by
        linarith only [hi,mul_le_mul_of_nonneg_left hW hg₀.le,mul_le_mul_of_nonneg_left hY hg₀.le]
      linarith only [mul_le_mul_of_nonneg_left hh hK.le,congrArg (fun t => t*D) hge]
    apply le_of_mul_le_mul_left _ hK
    unfold r G L
    linarith only [mul_le_mul_of_nonneg_left h₁ hp₂,mul_le_mul_of_nonneg_right hp₃ hD]
  have htilt (v) (hv' : v ∈ S) :
      |exitRow n γ p b v - exitRow n γ p b y| ≤ b * (2 * D) + n * M 6 := by
    obtain ⟨u,hu,hu',hs⟩ := test_linear hS hv' y (exitRow n γ p b)
      (by unfold exitRow; fun_prop) (by
        intro f w h'
        have hi := hasDerivAt_pi.mp h'
        exact (((hi 2).const_mul γ).sub (((hi 0).add (hi 7)).const_mul n)).add
          ((((hi 3).add (hi 5)).sub ((hi 5).const_mul p)).const_mul b))
    rw [q.return_drift hy hbe] at hs
    have hr : |p * k 5 * u 3 * (u 4 - y 4)| ≤ G * D := by
      rw [abs_mul,abs_of_nonneg (mul_nonneg (mul_pos hp₀ (hk 5)).le (hS.nonneg u hu 3))]
      have hi := mul_le_mul (hp u hu) (hv u hu) (abs_nonneg _) ((hS.nonneg u hu 3).trans (hp u hu))
      unfold G
      linarith only [mul_le_mul_of_nonneg_left hi (mul_pos hp₀ (hk 5)).le,
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (hy.1 4)).mp hW) (mul_pos hp₀ (hk 5)).le]
    have hi : |(k 0 - G) * obs y 3 u - r * obs y 5 u -
        p * k 5 * u 3 * (u 4 - y 4)| ≤ L * (2 * D) := by
      apply (abs_sub _ _).trans
      apply (add_le_add (abs_sub _ _) hr).trans
      have hG : 0 ≤ k 0 - G := sub_nonneg.mpr hp₁
      have hr₀ : 0 ≤ r := hp₂
      rw [abs_mul,abs_of_nonneg hG,abs_mul r,abs_of_nonneg hr₀]
      unfold L
      linarith only [mul_le_mul_of_nonneg_left (((h 3).bound u hu).trans hY) hG,
        mul_le_mul_of_nonneg_left ((h 5).bound u hu) hr₀,hC]
    apply hu'.trans
    apply le_of_mul_le_mul_left _ hL
    have he : L * (exitRow n γ p b u - exitRow n γ p b y) =
        b * ((k 0 - G) * obs y 3 u - r * obs y 5 u -
          p * k 5 * u 3 * (u 4 - y 4)) - n * k 0 * obs y 6 u := by
      unfold G r K L
      linarith only [hs]
    rw [← abs_of_pos hL,← abs_mul,he,abs_of_pos hL]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hb,abs_mul (n*k 0),abs_of_pos (mul_pos q.hn₀ (hk 0))]
    have hk₀ : k 0 ≤ L := le_add_of_nonneg_right hm.le
    linarith only [mul_le_mul_of_nonneg_left hi hb,
      mul_le_mul_of_nonneg_left ((h 6).bound u hu) (mul_pos q.hn₀ (hk 0)).le,
      mul_le_mul_of_nonneg_right hk₀ (mul_nonneg q.hn₀.le (h 6).pos)]
  have hw := q.return_pair hk hm hy hS h hY hp₀ hb hbe htilt hx
  rw [show obs y 3 x + (γ * obs y 2 x - n * obs y 0 x) =
    exitRow n γ 0 b x - exitRow n γ 0 b y + (1-b)*obs y 3 x by
      norm_num [exitRow,obs,Filters.read]; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hb')]
  linarith only [hw,mul_le_mul_of_nonneg_left (((h 3).bound x hx).trans hY) (sub_nonneg.mpr hb')]

end LeanTheory.CRN.Design.Critical.Driven

/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenEnergyGain

/-! # Complex occupancy with a throughput comparison -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}

/-- Moderate competition bounds free output throughout a compact core. -/
theorem BalanceRow.small_cap (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ho : 15 * m ≤ k 10) (hn : n ≤ 3.6)
    {x : State} (hx : x ∈ S) : x 6 ≤ 0.511 * R := by
  let L := balancedRow n γ θ j l β s δ
  obtain ⟨u,hu,hu',hs⟩ := peak_linear hS hx L
      (by unfold L balancedRow residual mixed; fun_prop) (by
    intro g z h
    have h' := hasDerivAt_pi.mp h
    have hv := (((((h' 6).add (h' 7)).sub ((h' 7).const_mul β)).add
      (((h' 3).add (h' 5)).const_mul (1-θ))).add ((h' 5).const_mul (θ*j))).add
      ((h' 2).const_mul l)
    have hw := (((((h' 3).add (h' 5)).sub ((h' 5).const_mul j)).const_mul θ).add
      ((h' 2).const_mul (γ-l))).sub (((h' 0).add (h' 7)).const_mul n)
    exact (hv.add (hw.const_mul (1-s))).add ((h' 7).const_mul (β-δ)))
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hxE : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have huE : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals u hu) 0
  have huR : u 4 + u 5 + u 6 + u 7 = R := congrFun (hS.totals u hu) 1
  have nu := hS.nonneg u hu
  have nx := hS.nonneg x hx
  have h₆ : u 6 ≤ y 6 + y 7 + E := by
    by_contra! hi
    unfold L at hs
    rw [q.drift R u huE] at hs
    have h₁ : u 4 - y 4 ≤ 0 := by
      linarith only [hi,ht,huR,he,nu 5,nu 7,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
    have h₂ : 0 < u 3 + u 5 + u 6 + u 7 - (y 3 + y 5 + y 6 + y 7) := by
      linarith only [hi,he,nu 3,nu 5,nu 7,hy.1 0,hy.1 1,hy.1 2,hy.1 7]
    linarith only [hs,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg q.hs q.ht) q.hj) (hk 5).le) (nu 3)) h₁,
      mul_nonneg (mul_nonneg (mul_nonneg q.hd (hk 8).le) (nu 0))
        (show 0 ≤ u 6 - y 6 by linarith only [hi,hy.1 7,hE]),mul_pos hm h₂]
  let c := (1-s)*n
  let a := s*θ
  let b := s*l+(1-s)*γ
  have ha : 0 ≤ a := mul_nonneg q.hs q.ht
  have ha' : a ≤ 1 := (mul_le_of_le_one_left q.ht q.s1).trans q.t1
  have hb : 0 ≤ b := add_nonneg (mul_nonneg q.hs q.hl)
    (mul_nonneg (sub_nonneg.mpr q.s1) (q.hl.trans q.lg))
  have hb' : b ≤ 1 := by
    unfold b
    linarith only [q.g1,mul_le_mul_of_nonneg_left q.lg q.hs]
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr q.s1) q.hn₀.le
  have hc' : c ≤ 3.6 := (mul_le_of_le_one_left q.hn₀.le (by linarith only [q.hs])).trans hn
  have eq (z : State) : L z = z 6 + z 7 - δ*z 7 + (1-a)*(z 3+z 5) +
      a*j*z 5 + b*z 2 - c*(z 0+z 7) := by
    unfold L balancedRow mixed residual a b c
    ring
  have hhi : L u ≤ u 6 + E := by
    rw [eq]
    linarith only [huE,nu 0,nu 1,mul_nonneg q.hd (nu 7),
      mul_nonneg hc (add_nonneg (nu 0) (nu 7)),mul_nonneg ha (nu 3),
      mul_le_mul_of_nonneg_right q.j1 (mul_nonneg ha (nu 5)),
      mul_le_mul_of_nonneg_right hb' (nu 2)]
  have hlo : x 6 - δ*E - 3.6*E ≤ L x := by
    rw [eq]
    have hx' : x 0 + x 7 ≤ E := by linarith only [hxE,nx 1,nx 2,nx 3,nx 5]
    linarith only [nx 7,mul_nonneg (sub_nonneg.mpr ha') (add_nonneg (nx 3) (nx 5)),
      mul_nonneg (mul_nonneg ha q.hj) (nx 5),mul_nonneg hb (nx 2),
      mul_le_mul_of_nonneg_left (show x 7 ≤ E by linarith only [hx',nx 0]) q.hd,
      mul_le_mul hc' hx' (add_nonneg (nx 0) (nx 7)) (by norm_num)]
  linarith only [hu',hhi,hlo,h₆,q.weight_cap hk hm hE hy hr hp ho,hr,hp,hE]

/-- Control the peak removal complex at the scale of competition. -/
theorem BalanceRow.fast_complex (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (ha : k 3 + k 4 ≤ k 0) (hh : y 7 ≤ 0.0625 * y 0)
    {c : ℝ} (hcap : ∀ x ∈ S, x 6 ≤ c * R)
    (hD : 0 < D) (hY : M 3 ≤ 3 * D) (hV : E * M 4 ≤ 0.76 * R * D) :
    (1 + n) * M 6 ≤ 0.265 * (6 * c + 0.76) * D := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hE : 0 < E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hR : 0 < R := by linarith only [hE,hr]
  let Q := k 9 + k 10 + m
  have hQ : 0 < Q := add_pos (add_pos (hk 9) (hk 10)) hm
  have h₀ := hy.2 0
  have h₂ := hy.2 2
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₂ h₇
  have hn := q.hn₀
  have hna : (1 + n) * y 0 ≤ E := by
    have hi : (k 3 + k 4 + m) * y 0 ≤ k 1 * y 1 := by
      linarith only [h₀,h₇,mul_le_mul_of_nonneg_right ha (hy.1 0).le,mul_pos hm (hy.1 7)]
    have hc : n * k 1 ≤ k 2 := q.hn.le.trans (mul_le_of_le_one_left (hk 2).le q.g1)
    have ht : y 2 + y 0 ≤ E := by linarith only [he,hy.1 0,hy.1 1,hy.1 3,hy.1 5,hy.1 7]
    apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 3) (hk 4)) hm)
    linarith only [mul_le_mul_of_nonneg_left hi hn.le,h₂,
      mul_le_mul_of_nonneg_right hc (hy.1 1).le,
      mul_le_mul_of_nonneg_left ht (add_pos (add_pos (hk 3) (hk 4)) hm).le]
  have hkR : k 8 * R ≤ 0.265 * Q := by
    have hv : 0.236 * R ≤ y 6 := by
      linarith only [hr,hp,hh,he,hE,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    apply le_of_mul_le_mul_right _ (hy.1 0)
    have hi := mul_le_mul_of_nonneg_left hh hQ.le
    unfold Q at hi ⊢
    linarith only [hi,h₇,mul_le_mul_of_nonneg_left hv (mul_pos (hk 8) (hy.1 0)).le,
      mul_pos (mul_pos (hk 8) hR) (hy.1 0)]
  have hx₀ : (1 + n) * (M 0 - M 6) ≤ 6 * D := by
    linarith only [(q.contrast_bound hk hm hy hS h ha).2.1,hY]
  have hn' := add_pos zero_lt_one hn
  obtain ⟨x,hx,u,hb,hu,hv⟩ := oriented hm hy hS h 6
  norm_num [rhs,hu] at hv
  have hxR := hcap x hx
  have hu' : (1 + n) * (u 0 - M 6) ≤ 6 * D := by
    linarith only [hx₀,mul_le_mul_of_nonneg_left (hb 0).2 hn'.le]
  have hov : (1 + n) * y 0 * u 4 ≤ 0.76 * R * D := by
    linarith only [hV,mul_le_mul_of_nonneg_left (hb 4).2 (mul_pos hn' (hy.1 0)).le,
      mul_le_mul_of_nonneg_right hna (h 4).pos]
  apply le_of_mul_le_mul_left _ hQ
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left ((hS.nonneg x hx 6).trans hxR) hR
  have hi := mul_le_mul_of_nonneg_right hkR
    (show 0 ≤ (6 * c + 0.76) * D by positivity)
  have hj := mul_pos hQ hD
  unfold Q at hi hj ⊢
  linarith only [hi,hj,congrArg (fun t => (1 + n) * t) hv,
    mul_le_mul_of_nonneg_left hu' (mul_nonneg (hk 8).le (hS.nonneg x hx 6)),
    mul_le_mul_of_nonneg_left hxR (mul_pos (hk 8) hD).le,
    mul_le_mul_of_nonneg_left hov (hk 8).le,mul_nonneg
      (mul_pos (mul_pos hn' (hk 8)) (hy.1 0)).le (h 6).pos]


/-- The removal peak at any chosen scale. -/
theorem turnover_removal (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7) (hh : y 7 ≤ 0.0625 * y 0)
    {b : ℝ} (hb : 0 < b)
    (hd : 0 ≤ D) (ht : b * (M 0 - M 6) ≤ D) (hv : b * y 0 * M 4 ≤ R * B) (hB : 0 ≤ B) :
    b * M 6 ≤ 0.265 * (D + B) := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hE : 0 < E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hR : 0 < R := by linarith only [hE,hr]
  let Q := k 9 + k 10 + m
  have hQ : 0 < Q := add_pos (add_pos (hk 9) (hk 10)) hm
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hkR : k 8 * R ≤ 0.265 * Q := by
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



/-- Dilution contributes to departure from the ADP pool. -/
theorem BalanceRow.throughput_scale (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hf : 3 * cycleRate k m ≤ 4 * k 0 + m) (hα : 2 ≤ Sensor.ratio k) :
    0.75 * n * (k 1 * y 1) ≤ (k 0 + m) * (y 1 + y 2) ∧
    1.5 * (k 1 * y 1) ≤ (k 0 + m) * (y 1 + y 2) := by
  have h₂ := hy.2 2
  norm_num [envz_field] at h₂
  have ht : n * (k 1 * y 1) = k 4 * y 2 := by
    linarith only [congrArg (fun t => t * y 1) q.hn,congrArg (fun t => γ * t) h₂,
      congrArg (fun t => t * y 2) q.hg]
  have hd : 2 * (k 1 * y 1) ≤ (k 4 + m) * y 2 := by
    unfold Sensor.ratio at hα
    rw [le_div_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))] at hα
    apply le_of_mul_le_mul_left _ (add_pos (hk 3) (hk 4))
    linarith only [mul_le_mul_of_nonneg_right hα (hy.1 1).le,
      congrArg (fun t => k 4 * t) h₂,mul_pos (mul_pos hm (hk 3)) (hy.1 2)]
  have hi := mul_le_mul_of_nonneg_right hf (add_pos (hy.1 1) (hy.1 2)).le
  constructor <;> linarith only [hi,cycle_balance hk hm hy,ht,hd,mul_pos hm (hy.1 1),
    mul_pos hm (hy.1 2)]

/-- The energy bound on donor displacement closes the slow ADP branch. -/
theorem BalanceRow.throughput_slow (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7) (hh : y 7 ≤ 0.0625 * y 0)
    (ha : k 0 ≤ k 3 + k 4)
    (hf : 3 * cycleRate k m ≤ 4 * k 0 + m) (hα : 2 ≤ Sensor.ratio k)
    (hD : 0 < D) (hX : M 0 ≤ D) (hV : E * M 4 ≤ y 4 * D)
    (hY : M 3 ≤ 2 * D) :
    M 0 < D ∧ M 6 ≤ 0.28 * D ∧
      ∀ z ∈ S, |γ * obs y 2 z - n * obs y 0 z| ≤ 4 * D := by
  obtain ⟨hn,h₂⟩ := q.throughput_scale hk hm hy hf hα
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
  have ha₀ : 2.5 * y 0 ≤ E := by
    have hi : 1.5 * y 0 ≤ y 1 + y 2 := by
      apply le_of_mul_le_mul_left _ hA
      linarith only [h₂,h₁]
    linarith only [hi,he,hy.1 1,hy.1 3,hy.1 5,hy.1 7]
  have ha₁ : 0.75 * n * y 0 ≤ E := by
    have hi : 0.75 * n * y 0 ≤ y 1 + y 2 := by
      apply le_of_mul_le_mul_left _ hA
      linarith only [hn,mul_le_mul_of_nonneg_left h₁ q.hn₀.le]
    linarith only [hi,he,hy.1 0,hy.1 1,hy.1 3,hy.1 5,hy.1 7]
  have h₄ : y 4 ≤ 0.76 * R := by linarith only [ht,hp,hy.1 5]
  have hv : 1 * y 0 * M 4 ≤ R * (0.31 * D) := by
    linarith only [hV,mul_le_mul_of_nonneg_right h₄ hD.le,
      mul_le_mul_of_nonneg_right ha₀ (h 4).pos,mul_pos hR hD]
  have hH : M 6 ≤ 0.28 * D := by
    by_contra! hx
    have hi : 1 * (M 0 - M 6) ≤ 0.72 * D := by linarith only [hx,hX]
    have hu := turnover_removal hk hm hy hS h hr hp hh zero_lt_one
      (by linarith only [hD] : 0 ≤ 0.72 * D) hi hv (by linarith only [hD])
    linarith only [hu,hx,hD]
  have hw : (k 0 + m) * (y 1 + y 2) * (M 0 - M 6) ≤ k 1 * y 1 * (M 3 - M 0) := by
    linarith only [nucleotide_full hk hm hy hS h ha,
      mul_nonneg (mul_pos hm (add_pos (hy.1 1) (hy.1 2))).le (h 6).pos]
  have hs : n * (M 0 - M 6) ≤ 2.67 * D := by
    rcases le_total (M 0) (M 6) with hu|hu
    · linarith only [mul_le_mul_of_nonneg_left hu q.hn₀.le,hD]
    apply le_of_mul_le_mul_left _ hB
    linarith only [hw,mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hu),
      mul_pos hB hD,
      mul_le_mul_of_nonneg_left hY hB.le,mul_nonneg hB.le (h 0).pos]
  have hv' : n * y 0 * M 4 ≤ R * (1.02 * D) := by
    linarith only [hV,mul_le_mul_of_nonneg_right h₄ hD.le,
      mul_le_mul_of_nonneg_right ha₁ (h 4).pos,mul_pos hR hD]
  have hh' := turnover_removal hk hm hy hS h hr hp hh q.hn₀
    (by linarith only [hD] : 0 ≤ 2.67 * D) hs hv' (by linarith only [hD])
  refine ⟨?_,hH,?_⟩
  · by_contra! hx
    have hi : 0 ≤ M 0 - M 6 := by linarith only [hx,hH,hD]
    have hh₀ : 1.5 * (M 0 - M 6) ≤ M 3 - M 0 := by
      apply le_of_mul_le_mul_left _ hB
      linarith only [hw,mul_le_mul_of_nonneg_right h₂ hi]
    linarith only [hh₀,hx,hH,hY,hD]
  intro z hz
  linarith only [q.stock_contrast hk hm hy hS h ha hs (by linarith only [hD]) z hz,hh',hD]


/-- The same closure for large competition when ADP exits rapidly. -/
theorem BalanceRow.throughput_fast (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7) (hh : y 7 ≤ 0.0625 * y 0)
    (ha : k 3 + k 4 ≤ k 0) (hn : 7 ≤ n)
    (hD : 0 < D) (hV : E * M 4 ≤ y 4 * D) (hY : M 3 ≤ 2 * D) :
    M 0 < D ∧ M 6 ≤ 0.28 * D ∧
      ∀ z ∈ S, |γ * obs y 2 z - n * obs y 0 z| ≤ 4.1 * D := by
  have hcap (x) (hx : x ∈ S) : x 6 ≤ 1 * R := by
    have h' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    linarith only [h',hS.nonneg x hx 4,hS.nonneg x hx 5,hS.nonneg x hx 7]
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hv : E * M 4 ≤ 0.76 * R * D := by
    linarith only [hV,mul_le_mul_of_nonneg_right
      (show y 4 ≤ 0.76 * R by linarith only [ht,hp,hy.1 5]) hD.le]
  have hb := q.fast_complex hk hm hy hS h hr hp ha hh hcap hD (by linarith only [hY,hD]) hv
  obtain ⟨hT,hX,hc⟩ := q.contrast_bound hk hm hy hS h ha
  refine ⟨?_,?_,?_⟩
  · by_contra! hx
    linarith only [hX,hb,hY,hx,hD,mul_le_mul_of_nonneg_right hn (h 0).pos]
  · linarith only [hb,hD,mul_le_mul_of_nonneg_right hn (h 6).pos]
  intro z hz
  linarith only [hc z hz,hT,hY,hb,hD]

end LeanTheory.CRN.Design.Critical.Driven

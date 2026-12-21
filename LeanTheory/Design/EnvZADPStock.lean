/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFilterRows

/-! # Confinement of the two ADP-side sensor species on complete trajectories -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Filters

open Phase Sensor Set

/-- The upper bound uses the entire regulator total as a possible
binding substrate, without assuming either free pool near equilibrium. -/
def adpFraction (k : Fin 11 → ℝ) (m R : ℝ) :=
  let K := k 9 + k 10 + m
  k 1 * (K + k 8 * R) / ((k 1 + m) * (K + k 8 * R) + k 0 * K)

theorem adp_stock_at {k : Fin 11 → ℝ} {m E R : ℝ} {S : Set State}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) {Y : ℝ} (hR : 0 < Y)
    (hy : ∀ z ∈ S, z 6 ≤ Y)
    (hS : Core k m E R S) {x : State} (hx : x ∈ S) :
    x 0 + x 7 ≤ adpFraction k m Y * E := by
  obtain ⟨M,h⟩ := peaks hS ⟨x,hx⟩ 0
  obtain ⟨u,hu,heu,hsu⟩ := at_peak hS (h 0)
  obtain ⟨v,hv,hev,hsv⟩ := at_peak hS (h 6)
  have hp (z : State) (hz : z ∈ S) : |obs 0 0 z| = z 0 + z 7 := by
    rw [show obs 0 0 z = z 0 + z 7 by simp [obs,read],
      abs_of_nonneg (add_nonneg (hS.nonneg z hz 0) (hS.nonneg z hz 7))]
  have hh (z : State) (hz : z ∈ S) : |obs 0 6 z| = z 7 := by
    rw [show obs 0 6 z = z 7 by norm_num [obs,read],
      abs_of_nonneg (hS.nonneg z hz 7)]
  have le (z : State) (hz : z ∈ S) : z 0 + z 7 ≤ u 0 + u 7 :=
    (hp z hz).symm.trans_le (((h 0).bound z hz).trans_eq (heu.symm.trans (hp u hu)))
  have h₁ : u 7 ≤ v 7 := (hh u hu).symm.trans_le
    (((h 6).bound u hu).trans_eq (hev.symm.trans (hh v hv)))
  have he : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals _ hu) 0
  have h₂ : u 1 ≤ E - (u 0 + u 7) := by
    linarith only [he,hS.nonneg u hu 2,hS.nonneg u hu 3,hS.nonneg u hu 5]
  have h₃ := hy v hv
  norm_num [speed,read,velocity,envz_field] at hsu hsv
  let K := k 9 + k 10 + m
  let W := K + k 8 * Y
  have hK : 0 < K := add_pos_of_pos_of_nonneg (add_pos (hk 9) (hk 10)) hm
  have hW : 0 < W := add_pos hK (mul_pos (hk 8) hR)
  have hc : W * u 7 ≤ k 8 * Y * (u 0 + u 7) := by
    apply (mul_le_mul_of_nonneg_left h₁ hW.le).trans
    unfold W K
    linarith only [hsv,mul_le_mul_of_nonneg_left (le v hv) (mul_pos (hk 8) hR).le,
      mul_le_mul_of_nonneg_left h₃ (mul_nonneg (hk 8).le (hS.nonneg v hv 0))]
  apply (le x hx).trans
  have hd := add_pos (mul_pos (add_pos_of_pos_of_nonneg (hk 1) hm) hW) (mul_pos (hk 0) hK)
  unfold adpFraction
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  have ht := mul_le_mul_of_nonneg_left hc (hk 0).le
  unfold W K at ht
  have hs := mul_le_mul_of_nonneg_left h₂ (mul_pos (hk 1) hW).le
  have hg := congrArg (fun z => W * z) hsu
  unfold W K at hs hg
  linarith only [ht,hs,hg]


theorem adp_stock {k : Fin 11 → ℝ} {m E R : ℝ} {S : Set State}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hR : 0 < R)
    (hS : Core k m E R S) {x : State} (hx : x ∈ S) :
    x 0 + x 7 ≤ adpFraction k m R * E := by
  apply adp_stock_at hk hm hR _ hS hx
  intro z hz
  have hr : z 4 + z 5 + z 6 + z 7 = R := congrFun (hS.totals _ hz) 1
  linarith only [hr,hS.nonneg z hz 4,hS.nonneg z hz 5,hS.nonneg z hz 7]

/-- Only the ADP-side states can contribute positively to the potential. -/
theorem stock_range_at {k : Fin 11 → ℝ} {m E R : ℝ} {S : Set State}
    {q : Chain} {O : ℝ} (l : Potential q O) (ho : 0 ≤ O)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) {Y : ℝ} (hR : 0 < Y)
    (hy : ∀ z ∈ S, z 6 ≤ Y)
    (hS : Core k m E R S) {x : State} (hx : x ∈ S) :
    l.L x ≤ (l.a + l.extra) * (adpFraction k m Y * E) := by
  obtain ⟨ha,_,_,hc,hp,_,ht⟩ := l.bounds ho
  have hd : 0 ≤ l.extra := le_max_left _ _
  have hu : (O + l.rate) / q.K - 1 ≤ l.extra := le_max_right _ _
  have hn := hS.nonneg x hx
  apply le_trans _ (mul_le_mul_of_nonneg_left (adp_stock_at hk hm hR hy hS hx) (add_nonneg ha hd))
  unfold Potential.L
  linarith only [mul_nonneg hd (hn 0),mul_le_mul_of_nonneg_right hu (hn 7),
    mul_nonpos_of_nonpos_of_nonneg ht (hn 2),mul_nonpos_of_nonpos_of_nonneg hp (hn 3),
    mul_nonpos_of_nonpos_of_nonneg (hc.trans hp) (hn 5)]

theorem stock_range {k : Fin 11 → ℝ} {m E R : ℝ} {S : Set State}
    {q : Chain} {O : ℝ} (l : Potential q O) (ho : 0 ≤ O)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hR : 0 < R)
    (hS : Core k m E R S) {x : State} (hx : x ∈ S) :
    l.L x ≤ (l.a + l.extra) * (adpFraction k m R * E) := by
  apply stock_range_at l ho hk hm hR _ hS hx
  intro z hz
  have hr : z 4 + z 5 + z 6 + z 7 = R := congrFun (hS.totals _ hz) 1
  linarith only [hr,hS.nonneg z hz 4,hS.nonneg z hz 5,hS.nonneg z hz 7]

end LeanTheory.CRN.Design.Critical.Filters

/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCoupledCap

/-! # Global stability without a donor restriction for fast ADP release -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}

/-- Control the peak removal complex at the scale of competition. -/
theorem BalanceRow.coupled_removal (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (ha : k 3 + k 4 ≤ k 0) (hh : y 7 ≤ 0.04 * y 0)
    (hcap : ∀ x ∈ S, x 6 ≤ 0.61 * R)
    (hD : 0 < D) (hY : M 3 ≤ 3 * D) (hV : E * M 4 ≤ R * D) :
    (1 + n) * M 6 ≤ 0.8 * D := by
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
  have hkR : k 8 * R ≤ 0.17 * Q := by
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
  have hov : (1 + n) * y 0 * u 4 ≤ R * D := by
    linarith only [hV,mul_le_mul_of_nonneg_left (hb 4).2 (mul_pos hn' (hy.1 0)).le,
      mul_le_mul_of_nonneg_right hna (h 4).pos]
  apply le_of_mul_le_mul_left _ hQ
  have hi := mul_le_mul_of_nonneg_right hkR hD.le
  have hj := mul_pos hQ hD
  unfold Q at hi hj ⊢
  linarith only [hi,hj,congrArg (fun t => (1 + n) * t) hv,
    mul_le_mul_of_nonneg_left hu' (mul_nonneg (hk 8).le (hS.nonneg x hx 6)),
    mul_le_mul_of_nonneg_left hxR (mul_pos (hk 8) hD).le,
    mul_le_mul_of_nonneg_left hov (hk 8).le,mul_nonneg
      (mul_pos (mul_pos hn' (hk 8)) (hy.1 0)).le (h 6).pos]


/-- Above the low competition regime the diluted ratio is at least
1.7, since ATP supply must cover the loss of phosphorylated regulator. -/
theorem load_lower (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (ha : 2 ≤ Sensor.ratio k) : 1.7 ≤ loadRatio k m := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₃ h₅
  have ht : 8 * y 2 ≤ y 6 + y 7 := by
    linarith only [he,hp,hr,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hf : 8 * m ≤ k 4 := by
    apply le_of_mul_le_mul_right _ (hy.1 2)
    linarith only [h₃,h₅,GrowingPair.flux hy,mul_le_mul_of_nonneg_left ht hm.le,
      mul_pos hm (add_pos (hy.1 3) (hy.1 5)),mul_pos (hk 10) (hy.1 7)]
  unfold Sensor.ratio at ha
  unfold loadRatio
  rw [le_div_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))] at ha
  rw [le_div_iff₀ (mul_pos (hk 1) (add_pos (add_pos (hk 3) (hk 4)) hm))]
  linarith only [ha,mul_le_mul_of_nonneg_left hf (hk 1).le,mul_pos (hk 1) (hk 3),
    mul_pos (hk 1) hm]

/-- Only the relative removal occupancy and a nucleotide ordering
are needed beyond the stimulated abundance and output ranges. -/
theorem coupled_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hh : y 7 ≤ 0.04 * y 0)
    (ha : k 3 + k 4 ≤ k 0) :
    Global k m E R := by
  rcases le_total (k 10) (15 * m) with ho|ho
  · exact Copy.Center.Facet.catalytic hk hm hE hy hr (by linarith only [hr,hp]) hp'
      (by linarith only [hh,hy.1 0]) (Or.inr ho)
  rcases le_total (Sensor.ratio k) 2 with hα|hα
  · exact Copy.Center.Facet.catalytic hk hm hE hy hr (by linarith only [hr,hp]) hp'
      (by linarith only [hh,hy.1 0]) (Or.inl hα)
  rcases le_total 7 (loadRatio k m) with hn|hn
  · exact balanced_global hk hm hE hy hr hp hp' hh ha hn
  have hn' := load_lower hk hm hy hr hp hα
  obtain ⟨γ,θ,j,l,w,β,s,δ,q⟩ := balanced_exists hk hm hy
  have hR : 0 < R := by linarith only [hr,hE]
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ v hv
  obtain ⟨M,h⟩ := peaks_exist hS ⟨v,hv⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨v,hv⟩ y
  let D := max (U 6) (E * (U 4 + U 5) / y 4)
  have hX : U 6 ≤ D := le_max_left _ _
  have hW : E * (U 4 + U 5) / y 4 ≤ D := le_max_right _ _
  have h₃ (x) (hx : x ∈ S) : x 3 ≤ E := by
    have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
    have h₀ := hS.nonneg x hx
    linarith only [he,h₀ 0,h₀ 1,h₀ 2,h₀ 5,h₀ 7]
  have hv₀ (x) (hx : x ∈ S) : |x 4 - y 4| ≤ U 4 + U 5 := by
    have ht' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    have he : x 4 - y 4 = -(obs y 4 x + obs y 5 x) := by
      norm_num [obs,Filters.read]
      linarith only [ht,ht']
    rw [he,abs_neg]
    exact (abs_add_le _ _).trans (add_le_add ((hu 4).bound x hx) ((hu 5).bound x hx))
  obtain ⟨hY,hC⟩ := coupled_stock hk hm hy hS hu h₃ hv₀ ha hX hW
  have hD : D ≤ 0 := by
    by_contra! hD
    have hV : E * U 4 ≤ R * D := by
      have h₄ : y 4 ≤ R := by linarith only [ht,hy.1 5,hy.1 6,hy.1 7]
      linarith only [(div_le_iff₀ (hy.1 4)).mp hW,mul_le_mul_of_nonneg_right h₄ hD.le,
        mul_nonneg hE.le (hu 5).pos]
    have hb := q.coupled_removal hk hm hy hS hu hr hp ha hh
      (fun _ h => q.free_cap hk hm hE hy hS hr hp' ho hn h) hD hY hV
    have hH : U 6 ≤ 0.30 * D := by
      linarith only [hb,mul_le_mul_of_nonneg_right hn' (hu 6).pos,hD]
    have hx : U 6 < D := by linarith only [hH,hD]
    have hw : E * (U 4 + U 5) / y 4 < D := by
      rw [div_lt_iff₀ (hy.1 4)]
      have hv' := q.output_peak hk hm hy hS hu (J := 7 * D) le_rfl ha hY hC hX
        (by linarith only [hb,hD])
      have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
        congrFun (equilibrium_totals hm y hy.2) 0
      have hi : 22 * E + 0.60 * δ * E < y 4 := by
        linarith only [q.weight_cap hk hm hE hy hr hp' ho,ht,hp',hr,hE,he,
          hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
      linarith only [mul_lt_mul_of_pos_right hi hD,
        mul_le_mul_of_nonneg_left hH (mul_nonneg hE.le q.hd),
        mul_le_mul_of_nonneg_left hv' hE.le,mul_le_mul_of_nonneg_left hC hE.le]
    exact (lt_irrefl D) (max_lt hx hw)
  have hzero : U 6 = 0 := le_antisymm (hX.trans hD) (hu 6).pos
  have hz : M 5 = 0 := by
    obtain ⟨x,hx,he⟩ := (h 5).attained
    exact le_antisymm (he.ge.trans (((hu 6).bound x hx).trans_eq hzero)) (h 5).pos
  obtain ⟨h₀,hz',ht',hv',hd⟩ := comparison hk hm hy hS h (recycle_bounds hk hm hy)
  rw [hz,mul_zero] at h₀ hz' ht' hv' hd
  apply recover hk hm hy hS hv
  intro i
  apply abs_nonpos_iff.mp
  apply ((h i).bound v hv).trans
  fin_cases i <;> norm_num <;> first | assumption | exact hz.le


/-- Replace the removal occupancy by a kinetic comparison at the
largest permitted total phosphorylated output. -/
theorem coupled_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hc : k 8 * (0.30 * R) ≤ 0.04 * (k 9 + k 10 + m))
    (ha : k 3 + k 4 ≤ k 0) :
    Global k m E R := by
  apply coupled_global hk hm hE hy hr hp hp' _ ha
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
  linarith only [h₇,mul_le_mul_of_nonneg_right hc (hy.1 0).le,
    mul_le_mul_of_nonneg_left hp' (mul_pos (hk 8) (hy.1 0)).le,
    mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 7)]

/-- An intermediate competition example with most sensor in the donor pool. -/
theorem coupled_example :
    let x : State := ![0.05,0.1,0.2,0.2485,25.15,0.4,9.4485,0.0015]
    let k : Fin 11 → ℝ := ![156,78.515,314,1,155,31.1515/(0.2485*25.15),1,30.3515/0.4,
      20.9045/(0.05*9.4485),1,20.9015/0.0015]
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      3 < loadRatio k 1 ∧ loadRatio k 1 < 4 ∧ 2 < Sensor.ratio k ∧
      0.64 < x 3 + x 5 ∧ x 6 + x 7 = 0.27 * 35 ∧ 20 < k 10 * x 7 := by
  intro x k
  have hk : ∀ i, 0 < k i := by intro i; fin_cases i <;> norm_num [k]
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> norm_num [x]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [x,k]
  have hg : Global k 1 1 35 := by
    apply coupled_test hk zero_lt_one zero_lt_one hx
    all_goals norm_num [x,k]
  refine ⟨hk,hx,hg,?_⟩
  norm_num [x,k,loadRatio,Sensor.ratio]

end LeanTheory.CRN.Design.Critical.Driven

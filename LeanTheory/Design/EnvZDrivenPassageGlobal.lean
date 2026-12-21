/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenPassageBox

/-! # A single sensor concentration test at arbitrary positive rates -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}

/-- At the stimulated output scale, a single ADP-bound sensor occupancy
test suffices, without any restriction on the kinetic constants. -/
theorem passage_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hr : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y 6 + y 7) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ha : E ≤ 1.01 * y 0) :
    Global k m E R := by
  let n := loadRatio k m
  have b := band_of hm hy hr hl hp ha
  by_cases hα : Sensor.ratio k ≤ 2
  · exact Copy.Center.Facet.catalytic hk hm hE hy hr (by linarith only [hl,hr]) hp
      (by linarith only [b.ha,hy.1 0]) (Or.inl hα)
  have hn' : 1.99 ≤ n := by
    apply le_of_mul_le_mul_right _ (hy.1 0)
    have ht : y 2 ≤ 0.01 * y 0 := by
      have hd := b.da
      unfold outside at hd
      linarith only [hd,hy.1 1,hy.1 3,hy.1 5]
    change _ ≤ loadRatio k m * y 0
    linarith only [ht,(load_eq hk hm hy).2.2.2,
      mul_lt_mul_of_pos_right (lt_of_not_ge hα) (hy.1 0),hy.1 0]
  have hn₀ : 0 < n := by linarith only [hn']
  have hR : 0 < R := by linarith only [hr,hE]
  rcases le_total (n * m) (k 10) with ho|ho
  case inr =>
    apply Copy.Center.Facet.transfer hk hm hE hy hr hl hp
      (by linarith only [b.ha,hy.1 0])
    have hF : k 4 * y 2 = n * ((k 0 + m) * y 0 + m * y 7) := (load_eq hk hm hy).2.2.1
    have h₃ := hy.2 3
    have h₅ := hy.2 5
    norm_num [envz_field] at h₃ h₅
    have hu : y 3 + y 5 ≤ 0.01 * y 0 := by
      have hd := b.da
      unfold outside at hd
      linarith only [hd,hy.1 1,hy.1 2]
    have hn' : 1 ≤ n := by linarith only [hn']
    linarith only [hF,h₃,h₅,mul_le_mul_of_nonneg_right ho (hy.1 7).le,
      mul_le_mul_of_nonneg_left b.ha (mul_pos hn₀ hm).le,mul_le_mul_of_nonneg_left hu hm.le,
      mul_le_mul_of_nonneg_right hn' (mul_pos hm (hy.1 0)).le,
      mul_pos (mul_pos hn₀ (hk 0)) (hy.1 0),mul_pos (mul_pos hn₀ hm) (hy.1 7),
      mul_pos (mul_pos hn₀ hm) (hy.1 0)]
  obtain ⟨γ,θ,j,l,w,β,q⟩ := mixing hk hm hy
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ v hv
  obtain ⟨M,h⟩ := peaks_exist hS ⟨v,hv⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨v,hv⟩ y
  have hh : U 6 = 0 := by
    by_contra hnz
    have h₆ := lt_of_le_of_ne (hu 6).pos (Ne.symm hnz)
    have hd : 0 < 0.8 * outside y := mul_pos (by norm_num) b.d
    have hc : 0 < 5 * outside y := mul_pos (by norm_num) b.d
    have ht : 0 < 0.02 * y 0 := mul_pos (by norm_num) (hy.1 0)
    let B := max (max (U 0 / (0.8 * outside y)) (U 4 / productPool y))
      (max (U 5 / (5 * outside y)) (U 6 / (0.02 * y 0)))
    have hB : 0 < B := (div_pos h₆ ht).trans_le ((le_max_right _ _).trans (le_max_right _ _))
    have e : Errors y U B := by
      constructor
      · rw [mul_comm _ B,← div_le_iff₀ hd]
        exact (le_max_left _ _).trans (le_max_left _ _)
      · rw [mul_comm _ B,← div_le_iff₀ b.p]
        exact (le_max_right _ _).trans (le_max_left _ _)
      · rw [mul_comm _ B,← div_le_iff₀ hc]
        exact (le_max_left _ _).trans (le_max_right _ _)
      rw [mul_comm _ B,← div_le_iff₀ ht]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hP (x) (hx : x ∈ S) : x 3 ≤ 2.2 * outside y := by
      have hi := q.general_reserve hk hm hE hy hS hr hl hp ha hn₀
        (c := 2.2) (by linarith only [hn']) ho hx
      unfold outside
      linarith only [hi,hS.nonneg x hx 1,hS.nonneg x hx 2,hS.nonneg x hx 5]
    have hh' : U 4 < productPool y * B ∧
        ∀ x ∈ S, x 3 * |x 4 - y 4| ≤ (0.71 * outside y * B) * y 4 := by
      rcases le_total n 40 with hn|hn
      · have hv' := q.moderate_error e b hB hk hm hy hS hu hP hn₀ ho hn
        refine ⟨by linarith only [hv',mul_pos b.p hB],?_⟩
        intro x hx
        have hr' : |x 4 - y 4| ≤ 0.23 * y 4 * B := by
          have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
          have ht' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
          have h₀ : x 4 - y 4 = -(obs y 4 x + obs y 5 x) := by
            norm_num [obs,Filters.read]
            linarith only [ht,ht']
          rw [h₀,abs_neg]
          apply (abs_add_le _ _).trans
          have hi : 0.5 * productPool y + 5 * outside y ≤ 0.23 * y 4 := by
            linarith only [b.free,b.da,b.ar,b.pr,b.p]
          linarith only [(hu 4).bound x hx,(hu 5).bound x hx,hv',e.c,
            mul_le_mul_of_nonneg_right hi hB.le]
        linarith only [mul_le_mul (hP x hx) hr' (abs_nonneg _) ((hS.nonneg x hx 3).trans
          (hP x hx)),mul_pos (mul_pos b.d hB) (hy.1 4)]
      have hP' (x) (hx : x ∈ S) : x 3 ≤ 1.5 * outside y := by
        have hi := q.general_reserve hk hm hE hy hS hr hl hp ha hn₀
          (c := 1.5) (by linarith only [hn]) ho hx
        unfold outside
        linarith only [hi,hS.nonneg x hx 1,hS.nonneg x hx 2,hS.nonneg x hx 5]
      refine ⟨q.output_error e b hB hk hm hy hS hu hP',?_⟩
      intro x hx
      have hi := e.regulator b hB hm hy hS hu hx
      linarith only [mul_le_mul (hP' x hx) hi (abs_nonneg _) ((hS.nonneg x hx 3).trans
        (hP' x hx)),mul_pos (mul_pos b.d hB) (hy.1 4)]
    have hx := e.passage b hB hk hm hy hS hu hh'.2
    have hy' := hh'.1
    have hc' := (e.wide_donor b hB hk hm hy hS hu hP).2.1
    have ht' := e.removal b hB hk hm hy hS hu
    apply lt_irrefl B
    exact max_lt (max_lt ((div_lt_iff₀ hd).mpr (by rw [mul_comm B]; exact hx))
      ((div_lt_iff₀ b.p).mpr (by rw [mul_comm B]; exact hy')))
      (max_lt ((div_lt_iff₀ hc).mpr (by linarith only [hc',mul_pos b.d hB]))
        ((div_lt_iff₀ ht).mpr (by rw [mul_comm B]; exact ht')))
  have hz : M 5 = 0 := by
    obtain ⟨x,hx,he⟩ := (h 5).attained
    exact le_antisymm (he.ge.trans (((hu 6).bound x hx).trans_eq hh)) (h 5).pos
  obtain ⟨ha,hz',ht,hv₀,hd⟩ := comparison hk hm hy hS h (recycle_bounds hk hm hy)
  rw [hz,mul_zero] at ha hz' ht hv₀ hd
  apply recover hk hm hy hS hv
  intro i
  apply abs_nonpos_iff.mp
  apply ((h i).bound v hv).trans
  fin_cases i <;> norm_num <;> first | assumption | exact hz.le

end LeanTheory.CRN.Design.Critical.Driven

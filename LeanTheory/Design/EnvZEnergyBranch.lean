/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZEnergyExample

/-! # Eliminating competition when chemical exit is slow -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Energy

open Phase Sensor Set Real Filters Driven


variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}

/-- Expand the association difference using equilibrium free output and
instantaneous ADP-bound sensor. Only the latter needs a total bound. -/
theorem return_bound (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) {c : ℝ}
    (hb : k 10 + k 0 * ratio k ≤ m * c)
    (h : k 8 * (y 6 * (2 * c / ratio k) + E * c) < k 9 + k 10 + m) :
    Global k m E R := by
  have ha := (coeff hk).1
  have ho : k 10 ≤ m * c := by linarith only [hb,mul_pos (hk 0) ha]
  have hw : Bounds k m c c c c c := by
    constructor <;> (try simp only [sub_self,mul_zero,zero_add,add_zero]) <;>
      first | exact hb | exact ho | exact le_rfl
  apply global_of_attractor hk hm hE hr y hy
  intro S hS _ w hw'
  obtain ⟨M,hp⟩ := peaks_exist hS ⟨w,hw'⟩ y
  obtain ⟨ha₀,hz,ht,hv,hd⟩ := Driven.comparison hk hm hy hS hp hw
  have hh : M 5 = 0 := by
    by_contra hn
    have hu := lt_of_le_of_ne (hp 5).pos (Ne.symm hn)
    have hpeak : Filters.Peak S (obs y 6) (M 5) := by
      exact hp 5
    obtain ⟨x,hx,he,hs⟩ := at_peak hS hpeak
    have h₇ := hy.2 7
    norm_num [Filters.speed,Filters.read,velocity,envz_field] at hs h₇
    have hA : |obs y 0 x| ≤ 2 * c / ratio k * M 5 := by
      have h₀ := (hp 0).bound x hx
      have h₁ := (hp 1).bound x hx
      have hi : value k y 1 x - value k y 0 x = ratio k * obs y 0 x := by
        norm_num [value,changeRows]
      rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm,← abs_of_pos ha,← abs_mul,← hi]
      linarith only [abs_sub (value k y 1 x) (value k y 0 x),h₀,h₁,ha₀,hz]
    have hP : |obs y 4 x| ≤ c * M 5 := ((hp 3).bound x hx).trans hv
    have hx₀ : 0 ≤ x 0 := hS.nonneg x hx 0
    have he₀ : x 0 ≤ E := by
      have he' : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
      linarith only [he',hS.nonneg x hx 1,hS.nonneg x hx 2,hS.nonneg x hx 3,
        hS.nonneg x hx 5,hS.nonneg x hx 7]
    have hid : (k 9 + k 10 + m + k 8 * (y 6 + x 0)) * obs y 6 x =
        k 8 * (y 6 * obs y 0 x + x 0 * obs y 4 x) := by
      norm_num [obs,Filters.read]
      linarith only [hs,h₇]
    have hq := add_pos (add_pos (hk 9) (hk 10)) hm
    have hj := mul_pos (hk 8) (add_pos_of_pos_of_nonneg (hy.1 6) hx₀)
    have h₁ := congrArg abs hid
    rw [abs_mul,abs_of_pos (add_pos hq hj),he,abs_mul,abs_of_pos (hk 8)] at h₁
    have h₂ := abs_add_le (y 6 * obs y 0 x) (x 0 * obs y 4 x)
    rw [abs_mul,abs_mul,abs_of_pos (hy.1 6),abs_of_nonneg hx₀] at h₂
    have h₃ := h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hA (hy.1 6).le)
      (mul_le_mul he₀ hP (abs_nonneg _) hE.le))
    linarith only [h₁,mul_le_mul_of_nonneg_left h₃ (hk 8).le,
      mul_lt_mul_of_pos_right h hu,mul_pos hj hu]
  rw [hh,mul_zero] at ha₀ hz ht hv hd
  apply Driven.recover hk hm hy hS hw'
  intro i
  apply abs_nonpos_iff.mp
  apply ((hp i).bound w hw').trans
  fin_cases i <;> norm_num <;> first | assumption | exact hh.le

/-- With slow supply the observed pool requires appreciable competition. -/
theorem competition_floor (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hl : 7 * E ≤ y 6 + y 7)
    (hh : 16 * y 7 ≤ y 0) (hs : k 0 * ratio k ≤ 5 * m) : 1.8 ≤ ratio k := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hx : y 0 + y 7 ≤ E := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5]
  have drift := potential_drift hk m E R y
  rw [show velocity k m E R y = 0 from funext hy.2,
    show D k 0 = 0 by simp [D,Cut.total,H,A,Z,T]] at drift
  obtain ⟨ha,_,hb,_⟩ := coeff hk
  have hu : D k y ≤ 5 * E := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [drift,mul_le_mul_of_nonneg_right hs (hy.1 0).le,
      mul_pos (mul_pos (mul_pos (hk 8) hb) (hy.1 0)) (hy.1 6),
      mul_le_mul_of_nonneg_left hx hm.le,mul_pos hm (hy.1 7)]
  have hβ : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr
    (le_add_of_nonneg_left (hk 9).le)
  have hτ : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr
    (le_add_of_nonneg_right (hk 4).le)
  unfold D Cut.total H A Z T at hu
  apply le_of_mul_le_mul_right _ hE
  linarith only [hu,hl,hx,hh,hE,hy.1 3,hy.1 5,mul_le_mul_of_nonneg_left hx ha.le,
    mul_le_mul_of_nonneg_right hβ (hy.1 7).le,mul_le_mul_of_nonneg_right hτ (hy.1 2).le]

/-- No nucleotide competition restriction and no fixed lower phosphorylation fraction. -/
theorem slow_exit (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (hl : 7 * E ≤ y 6 + y 7)
    (hr' : 2 * R ≤ 3 * y 4) (hh : 16 * y 7 ≤ y 0) (hK : k 9 + k 10 ≤ 3.4 * m) :
    Global k m E R := by
  rcases le_total (5 * m) (k 0 * ratio k) with hs|hs
  · obtain ⟨hw,hf⟩ := pool_flux hk hm hE hy hl hh hK
    exact averaged hk hm hE hr hy hr' hs (by linarith only [hK,hm]) hw hf
  have ha := competition_floor hk hm hE hy hl hh hs
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hu : 6 * E ≤ y 6 := by
    linarith only [hl,he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5]
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hq : 16 * k 8 * y 6 ≤ k 9 + k 10 + m := by
    apply le_of_mul_le_mul_right _ (hy.1 0)
    linarith only [h₇,mul_le_mul_of_nonneg_left hh
      (add_pos (add_pos (hk 9) (hk 10)) hm).le]
  apply return_bound hk hm hE hr hy (c := 8.4) (by linarith only [hs,hK,hk 9])
  have hv : 2 * 8.4 / ratio k ≤ 10 :=
    (div_le_iff₀ (coeff hk).1).mpr (by linarith only [ha])
  linarith only [hq,mul_le_mul_of_nonneg_left hv (mul_pos (hk 8) (hy.1 6)).le,
    mul_le_mul_of_nonneg_left hu (hk 8).le,mul_pos (hk 8) (hy.1 6)]

/-- Totals and phosphorylation suffice to check the free regulator hypothesis. -/
theorem thirty (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hR : 30 * E ≤ R)
    (hl : 7 * E ≤ y 6 + y 7) (hu : y 6 + y 7 ≤ 0.30 * R)
    (hh : 16 * y 7 ≤ y 0) (hK : k 9 + k 10 ≤ 3.4 * m) : Global k m E R := by
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  apply slow_exit hk hm hE (by linarith only [hE,hR]) hy hl _ hh hK
  linarith only [hr,he,hR,hu,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]

end LeanTheory.CRN.Design.Critical.Copy.Center.Energy

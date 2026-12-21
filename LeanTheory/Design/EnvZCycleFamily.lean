/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCycleGlobal

/-! # A fixed-total family extending to arbitrarily slow ADP capture -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor Filters

def captureRates (B : ℝ) : Fin 11 → ℝ :=
  ![10,B,116,1,376/15,160/11,1,14,22/7,20,1]

/-- The phosphorylation range follows from the balances in this family. -/
theorem capture_range (B : ℝ) (hB : B ≤ 6) (x : State)
    (hx : Growth.PositiveSteady (captureRates B) 1 1 35 x) :
    7 ≤ x 6 + x 7 ∧ x 6 + x 7 ≤ 8.1 := by
  have tx := equilibrium_totals zero_lt_one x hx.2
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = 1 := congrFun tx 0
  have ht : x 4 + x 5 + x 6 + x 7 = 35 := congrFun tx 1
  have h₀ := hx.2 0
  have h₂ := hx.2 2
  have h₃ := hx.2 3
  have h₅ := hx.2 5
  have h₆ := hx.2 6
  have h₇ := hx.2 7
  norm_num [envz_field,captureRates] at h₀ h₂ h₃ h₅ h₆ h₇
  have hf : 14 * x 5 = x 6 + 2*x 7 := by linarith only [h₆,h₇]
  have hp : 376/15 * x 2 = 15*x 5 + x 3 := by linarith only [h₃,h₅]
  constructor
  · by_contra! h
    have hr : 27 ≤ x 4 := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
    have hh : x 7 ≤ x 0 := by
      linarith only [h₇,mul_le_mul_of_nonneg_left
        (show x 6 ≤ 7 by linarith [hx.1 7]) (hx.1 0).le]
    have ha : 11*x 0 + x 7 ≤ 6*x 1 := by
      linarith only [h₀,h₇,mul_le_mul_of_nonneg_right hB (hx.1 1).le]
    linarith only [he,h₂,h₅,hf,hp,h,hh,ha,mul_le_mul_of_nonneg_left hr (hx.1 3).le]
  · linarith only [he,h₂,hf,hp,hx.1 0,hx.1 3,hx.1 7]

theorem capture_test (B f : ℝ) (hu : f * 35 ≤ 8.1) :
    exitTest (captureRates B) 35 f 0 ∧ timeTest (captureRates B) 1 35 f 1 0 := by
  have h : 0 < (1-f)*35 := by linarith
  have h' : 0 < (1-f)*35-1 := by linarith
  constructor
  · norm_num [exitTest,captureRates]
    field_simp
    linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 305312 * 15 * 11) (show 0 ≤ 1-f by linarith)]
  · norm_num [timeTest,captureRates]
    field_simp
    have hw : 22*f*35*15*11 / (35*(1-f)-1) ≤ 1200 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith

theorem fixed_family (B : ℝ) (hb : 0 < B) (hB : B ≤ 6) :
    Cut.ClassGlobal (captureRates B) 1 1 35 ∧
      100 ≤ B * Sensor.ratio (captureRates B) := by
  have hk : ∀ i, 0 < captureRates B i := by
    intro i
    fin_cases i <;> norm_num [captureRates]; assumption
  obtain ⟨x,hx⟩ := Growth.equilibrium_exists hk zero_lt_one zero_lt_one (by norm_num : (0:ℝ)<35)
  have tx := equilibrium_totals zero_lt_one x hx.2
  obtain ⟨hl,hu⟩ := capture_range B hB x hx
  let f := (x 6 + x 7) / 35
  have hf : x 6 + x 7 = f * 35 := by unfold f; ring
  obtain ⟨hd,h⟩ := capture_test B f (by linarith)
  constructor
  · exact capture_independent _ 1 1 35 f 0 x hk zero_le_one one_pos hx tx (by norm_num) hf
      (by linarith) (by linarith) le_rfl hd h
  · norm_num [Sensor.ratio,captureRates]
    field_simp
    norm_num

/-- At one endpoint the preceding explicit growth and occupancy tests fail. -/
theorem capture_separation (f : ℝ) (hl : 7 ≤ f * 35) :
    let k := captureRates 6
    ¬ (Sensor.ratio k ≤ 2 ∨ turnoverTest k 35 ∨ removalTest k 1 1 35 f ∨
      stockTest k 1 1 35 f ∨ fastCycle k 1 1 35 f) ∧
      ¬ ∃ r v t p c, ReturnBound k r v t p c ∧
        2 * Sensor.ratio k * (k 0 + 1) ≤ (11 * 35 / 150 - 1) * (1 + v) := by
  intro k
  have hd : 8 ≤ loadRate 1 1 35 f := by unfold loadRate; linarith
  have hd' : 8 ≤ stockRate k 1 1 35 f := by
    apply le_min hd
    norm_num [k,captureRates,ceiling]
  have h₁ : 16 ≤ Sensor.ratio k := by norm_num [Sensor.ratio,k,captureRates]
  have h (d : ℝ) (h₀ : 8 ≤ d) :
      1.7 ≤ (d + k 8 * (f*35) * ((k 10 + d)/(k 9+k 10))) / k 0 := by
    norm_num [k,captureRates]
    linarith only [hl,h₀,mul_le_mul hl h₀ (by norm_num) (by linarith)]
  constructor
  · rintro (hα|ht|hr|hs|hc)
    · linarith
    · norm_num [k,captureRates,turnoverTest,ceiling,Sensor.ratio,max_def] at ht
    · unfold removalTest at hr
      dsimp only at hr
      exact (show (6:ℝ)/5 < 1.7 by norm_num).not_ge
        ((h _ hd).trans ((le_add_of_nonneg_right (le_max_left _ _)).trans hr))
    · have hm : min 1 (2 * adpFraction k 1 35) = 1 := by
        norm_num [adpFraction,k,captureRates,min_def]
      unfold stockTest at hs
      dsimp only at hs
      rw [hm,mul_one,mul_one] at hs
      have he := (le_min (show 1.7 ≤ Sensor.ratio k by linarith) (h _ hd')).trans
        (le_add_of_nonneg_right (le_max_left 0 ((k 10 + stockRate k 1 1 35 f)/(k 9+k 10)-1)))
      linarith only [he,hs]
    · exact (show ¬ Sensor.ratio k ≤ 5 by linarith) hc.1
  · rintro ⟨r,v,t,p,c,hb,hw⟩
    have hh := hb.free
    norm_num [k,captureRates,Sensor.ratio] at hh hw
    linarith only [hh,hw,hb.ht]

end LeanTheory.CRN.Design.Critical.Damping

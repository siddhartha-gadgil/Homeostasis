/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSectorGlobal

/-! # A global test using free ADP occupancy and catalytic flux -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor

/-- Catalytic removal compensating at least the dilution of free OmpR-P
allows a test with no lower bound on the speed of return to the ADP branch. -/
theorem measured (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (ha : Sensor.ratio k ≤ 2) (hd : loadRate m E R f ≤ k 9)
    (hocc : E ≤ 2 * x 0) (hflux : m * x 6 ≤ k 10 * x 7) :
    Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have lo := mul_le_mul_of_nonneg_right hf₀ hr.le
  have hi := mul_le_mul_of_nonneg_right hf₁ hr.le
  have hy : 13 / 2 * E ≤ x 6 := by linarith [hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  have hr' : 24 * E ≤ x 4 := by linarith [hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have hr'' : 2 / 3 * R ≤ x 4 := by linarith [hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have hρ : x 6 + E ≤ 1 / 3 * R := by linarith [hx.1 7]
  obtain ⟨l⟩ := equilibrium_potential k m E R x hk hm hx tx
    (by change Sensor.ratio k * E ≤ x 6; linarith [mul_le_mul_of_nonneg_right ha hE.le])
  have hK : k 10 ≤ (freeze k x hk hx.1).K := le_add_of_nonneg_left (hk 9).le
  have hl := (l.range (hk 10).le hK x (fun i => (hx.1 i).le) tx).1
  have hload : l.rate * E ≤ m * (x 6 + E) := by
    rw [potential_rate k m E R x hk hx l tx]
    apply mul_le_mul_of_nonneg_left _ hm
    unfold Potential.W
    linarith
  have hn : l.rate ≤ k 9 := by
    apply le_trans _ hd
    apply (le_div_iff₀ hE).mpr
    exact hload.trans (mul_le_mul_of_nonneg_left (by linarith [hx.1 7]) hm)
  have hO : (k 10 + l.rate) / (freeze k x hk hx.1).K ≤ 1 := by
    apply (div_le_one (add_pos (hk 9) (hk 10))).mpr
    linarith
  have hu : m ≤ k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0 := by
    have hbal := hx.2 7
    norm_num [envz_field] at hbal
    apply le_of_mul_le_mul_right _ (hx.1 6)
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (le_div_iff₀ (add_pos (hk 9) (hk 10))).mpr
    have h₁ : (k 9 + k 10) * x 7 ≤ k 8 * x 0 * x 6 := by
      linarith only [hbal,mul_nonneg hm (hx.1 7).le]
    linarith only [mul_le_mul_of_nonneg_right hflux (add_pos (hk 9) (hk 10)).le,
      mul_le_mul_of_nonneg_left h₁ (hk 10).le,
      mul_nonneg (mul_nonneg (mul_nonneg (hk 8).le l.nonneg) (hx.1 0).le) (hx.1 6).le]
  have hv : l.rate * x 3 / x 4 ≤ m / 4 := by
    apply (div_le_iff₀ (hx.1 4)).mpr
    have hp : 2 * x 3 ≤ E := by linarith [hx.1 1,hx.1 2,hx.1 5,hx.1 7]
    linarith only [mul_le_mul_of_nonneg_left hp l.nonneg,hload,
      mul_le_mul_of_nonneg_left hρ hm,mul_le_mul_of_nonneg_left hr'' hm]
  apply sector_global k m E R (1/3) x hk hm hE hr hx tx l hρ (by norm_num) (by norm_num)
    (3*E) 2 (1/4) (84/25*E) 1.012 (by norm_num) (by norm_num) (by positivity) hocc
  · have nv := div_nonneg (mul_nonneg l.nonneg (hx.1 3).le) (hx.1 4).le
    have h := mul_le_mul (le_add_of_nonneg_right nv : m ≤ _) hu hm (add_nonneg hm nv)
    linarith only [h,pow_le_pow_left₀ nv hv 2]
  · nlinarith [sq_nonneg E]
  · have he' : l.extra = 0 := max_eq_left (sub_nonpos.mpr hO)
    have hα : l.a ≤ Sensor.ratio k := (l.bounds (hk 10).le).2.1
    exact mul_le_mul_of_nonneg_right (by linarith) hE.le
  · unfold SectorEnergy.gain
    rw [one_div,inv_mul_eq_div,one_div,inv_mul_eq_div]
    have a : 84 / 25 * E / x 6 ≤ 0.517 := (div_le_iff₀ (hx.1 6)).mpr (by linarith)
    have b : (84 / 25 * E + E / 2 + (3 * E + 1 / 3 * E) + (3 * E + E)) /
        x 4 ≤ 0.467 := (div_le_iff₀ (hx.1 4)).mpr (by linarith)
    linarith only [a,b]

open Filters

def sample : Fin 11 → ℝ :=
  ![14,76,144,1,142,1420/279,1,140,54/23,10,70]

def point : State := ![1/2,1/10,1/10,1/10,279/10,1/10,69/10,1/10]

theorem balances : (∀ i, 0 < sample i) ∧ Growth.PositiveSteady sample 1 1 35 point ∧
    envzCons point = ![1,35] ∧ point 6 + point 7 = 1/5 * 35 := by
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [sample]
  · intro i
    fin_cases i <;> norm_num [point]
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [sample,point]
  · funext i
    fin_cases i <;> norm_num [envzCons,point]
  · norm_num [point]

/-- The example defeats even the variable-weight return test at any floor. -/
theorem separation :
    let k := sample
    Cut.ClassGlobal k 1 1 35 ∧
      ¬ (Sensor.ratio k ≤ 6/5 ∨ turnoverTest k 35 ∨ removalTest k 1 1 35 (1/5) ∨
        stockTest k 1 1 35 (1/5) ∨ fastCycle k 1 1 35 (1/5)) ∧
      ¬ ∃ r v t p c, ReturnBound k r v t p c ∧
        2 * Sensor.ratio k * (k 0 + 1) ≤ (11 * 35 / 150 - 1) * (1 + v) := by
  obtain ⟨hk,hx,tx,hf⟩ := balances
  refine ⟨measured sample 1 1 35 (1/5) point hk zero_le_one one_pos hx tx (by norm_num)
    hf le_rfl (by norm_num) (by norm_num [Sensor.ratio,sample])
    (by norm_num [loadRate,sample]) (by norm_num [point]) (by norm_num [point,sample]),?_,?_⟩
  · norm_num [turnoverTest,removalTest,stockTest,fastCycle,stockRate,ceiling,loadRate,
      adpFraction,Sensor.ratio,sample,min_def,max_def]
  · rintro ⟨r,v,t,p,c,h,hw⟩
    have hf' := h.free
    have ha := h.atp
    norm_num [Sensor.ratio,sample] at hw hf' ha
    have hv : 35 ≤ v := by linarith only [hw]
    linarith only [hf',ha,h.hp,h.hc,hv,mul_le_mul_of_nonneg_right hv (zero_le_one.trans h.ht)]

end LeanTheory.CRN.Design.Critical.Damping

/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCycleBalance
public import LeanTheory.Design.EnvZAssayWindow

/-! # Retaining transfer feedback in the denominator -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor

/-- A sufficient condition from the discriminant of the quadratic
obtained by keeping the full denominator of the transfer share. -/
theorem fraction_cost {G L w z : ℝ} (hg : 0 < G) (hw : 0 ≤ w)
    (hz : z ≤ G * (1 - w) + L)
    (hd : (2 + L - G) ^ 2 ≤ 8 * G * (2 - G - L)) :
    z ≤ 2 ∧ w / (2 + w) ≤ 1 / 4 * (2 - z) := by
  have hp : 0 < 2 + w := by linarith only [hw]
  have ht : w / (2 + w) ≤ 1 / 4 * (2 - z) := by
    rw [div_le_iff₀ hp]
    apply le_of_mul_le_mul_left _ hg
    linarith only [hd,sq_nonneg (2 * G * w - (2 + L - G)),
      mul_le_mul_of_nonneg_left hz (mul_pos hg hp).le]
  exact ⟨by linarith only [ht,div_nonneg hw hp.le],ht⟩

theorem fraction_share {w v d : ℝ} (hw : 0 ≤ w) (hd : 0 < d) (hv : 0 ≤ v)
    (h : v ≤ 1 / 4 * (2 - (2 - 2 * w)) * d) :
    v / (d + v) ≤ w / (2 + w) := by
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hd hv) (by linarith only [hw])]
  linarith only [h]

theorem fraction_budget (k : Fin 11 → ℝ) (m E R : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) (l : Potential (freeze k x hk hx.1) (k 10))
    {G L : ℝ} (ha : Sensor.ratio k ≤ G) (he : l.extra ≤ L)
    (hd : (2 + L - G) ^ 2 ≤ 8 * G * (2 - G - L))
    (hr : x 5 + x 6 + x 7 ≤ 2 * (1 / 4) * x 4) :
    let z := l.a + l.extra
    let u := k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0
    let v := l.rate * x 3 / x 4
    z ≤ 2 ∧ v / (m + u + v) ≤ 1 / 4 * (2 - z) := by
  intro z u v
  let q := freeze k x hk hx.1
  let w := 1 + l.p - l.rate / k 7
  have hα : 0 < competition q := div_pos (mul_pos q.hC q.hF) (mul_pos q.hB (add_pos q.hD q.hF))
  have hg := hα.trans_le ha
  obtain ⟨hw,ht,_⟩ := accounting l
  have hw' : 0 ≤ w := le_trans (mul_nonneg l.nonneg
    (div_pos (add_pos q.hJ q.hI) (mul_pos q.hJ q.hg)).le) hw.ge
  have hc : 0 ≤ cycle q := (add_pos (div_pos (add_pos (add_pos q.hC q.hD) q.hF)
    (mul_pos q.hC q.hF)) (one_div_pos.mpr q.hJ)).le
  have hl : l.a ≤ G * (1 - w) := by
    have hb : 1 / G ≤ 1 / competition q := one_div_le_one_div_of_le hα ha
    have hu : 1 / G * l.a ≤ 1 - w := by
      change 1 / G * l.a ≤ 1 - (1 + l.p - l.rate / q.J)
      linarith only [hw,ht,mul_nonneg l.nonneg hc,
        mul_le_mul_of_nonneg_right hb (l.bounds (hk 10).le).1]
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hg] at hu
    rwa [mul_comm G]
  have hz : z ≤ G * (1 - w) + L := add_le_add hl he
  obtain ⟨hz',hc'⟩ := fraction_cost hg hw' hz hd
  have hu : 0 < u := mul_pos (mul_pos (hk 8) (div_pos
    (add_pos_of_pos_of_nonneg (hk 10) l.nonneg) (add_pos (hk 9) (hk 10)))) (hx.1 0)
  have hv : 0 ≤ v := div_nonneg (mul_nonneg l.nonneg (hx.1 3).le) (hx.1 4).le
  have hb := (share_of_width k m E R x hk hm hx l (2 - 2 * w)
    (by unfold w; linarith) hr).2
  exact ⟨hz',(fraction_share hw' (add_pos_of_nonneg_of_pos hm hu) hv hb).trans hc'⟩


theorem fraction_global (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    {G L : ℝ} (ha : Sensor.ratio k ≤ G) (hL : 0 ≤ L)
    (hb : loadRate m E R f ≤ k 9 + L * (k 9 + k 10))
    (hd : (2 + L - G) ^ 2 ≤ 8 * G * (2 - G - L)) :
    Cut.ClassGlobal k m E R := by
  have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have hg := hα.trans_le ha
  have hg' : G ≤ 2 := by
    have hn := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hd)
      (mul_pos (by norm_num : (0:ℝ) < 8) hg)
    linarith only [hn,hL]
  have hr : 0 < R := by linarith
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have lo := mul_le_mul_of_nonneg_right hf₀ hr.le
  have hi := mul_le_mul_of_nonneg_right hf₁ hr.le
  have hc : x 5 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have hh : x 7 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  obtain ⟨l⟩ := equilibrium_potential k m E R x hk hm hx tx
    (by change Sensor.ratio k * E ≤ x 6; linarith [mul_le_mul_of_nonneg_right (ha.trans hg') hE.le])
  have hl := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) x
    (fun i => (hx.1 i).le) tx).1
  have hr' : l.rate ≤ loadRate m E R f := by
    apply (le_div_iff₀ hE).mpr
    rw [potential_rate k m E R x hk hx l tx]
    exact mul_le_mul_of_nonneg_left (by unfold Potential.W; linarith [hx.1 7]) hm
  have hcost : l.extra ≤ L := by
    apply max_le hL
    rw [sub_le_iff_le_add]
    apply (div_le_iff₀ (freeze k x hk hx.1).hK).mpr
    change k 10 + l.rate ≤ (L + 1) * (k 9 + k 10)
    linarith only [hr',hb]
  obtain ⟨hz',hj⟩ := fraction_budget k m E R x hk hm hx l ha hcost hd
    (by linarith only [ht,hf,hi,hR,hc,hr])
  let z := l.a + l.extra
  have hz : 0 ≤ z := add_nonneg (l.bounds (hk 10).le).1 (le_max_left _ _)
  have hw : Width l x E ((1+z-2*z*(max 0 (x 7 - E/2) / E))*E) := by
    rcases le_total (x 7 - E/2) 0 with h|h
    · left
      simp [max_eq_left h,z,add_assoc]
    right; right
    rw [max_eq_right h,sub_mul,mul_assoc (2*z),div_mul_cancel₀ _ hE.ne']
    unfold z
    linarith only [mul_nonneg (l.bounds (hk 10).le).1 (hx.1 0).le]
  have hupp : ∀ S, Core k m E R S → ∀ y ∈ S, l.L y ≤ z * E :=
    fun _ h _ hy => (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le)
      _ (h.nonneg _ hy) (h.totals _ hy)).2.1
  obtain ⟨ρ,Y,a,b,n,t,g⟩ := Share.cover E R (x 6) (x 4) (x 7) (hx.1 7).le hE hR
    (by linarith) (by linarith) (by linarith)
  obtain ⟨h₁,h₂,h₃,h₄,hs⟩ := Share.band_gain E R (x 6) (x 4) (x 7) ρ Y a b n t z
    hE (hx.1 6) (hx.1 4) hh hz hz' g
  apply from_endpoints k m E R ρ x hk hm hE hr hx tx l g.pool g.low g.high
    ((1+z)*E) (fun S hS hb y hy => by linarith only [hupp S hS y hy])
  intro Z _ _ _ _ y ty _ hy
  have hρ := g.low
  exact endpoint_share k m E R _ x hk hm hE hx tx l hj y ty _ _ _ h₁ h₂ h₃ h₄
    1.012 _ ((1+z)*E + ρ*E) ((1+z)*E + E) (by norm_num)
    (by positivity) (by positivity) hw hy hs


/-- At most ten and a half phosphorylated regulators per sensor,
including the removal complex. -/
theorem fraction_pair (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hp : f * R ≤ 10.5 * E) (ha : Sensor.ratio k ≤ 8 / 5)
    (ho : 35 * m ≤ k 9 + k 10) : Cut.ClassGlobal k m E R := by
  apply fraction_global k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ ha
    (L := 1/3) (by norm_num) _ (by norm_num)
  apply (div_le_iff₀ hE).mpr
  linarith only [mul_le_mul_of_nonneg_left hp hm,mul_le_mul_of_nonneg_right ho hE.le,
    mul_pos (hk 9) hE,mul_nonneg hm hE.le]

/-- A finite-reading version with a lower ADP fraction and a shorter
doubling time requirement at the 35-fold abundance scale. -/
theorem fraction_readings (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hp : f * R ≤ 10.5 * E)
    {j l : Fin 11 → ℝ} (hj : ∀ i, 0 < j i) (hl : 0 ≤ l 7) (hl' : 0 ≤ l 10)
    (ha : Sensor.ratio k ≤ Sensor.ratio j) (hc : l 10 ≤ k 10)
    {E₁ E₂ R₂ u s T : ℝ} {y z : ℝ → State}
    (hw : Assay.Window j E₁ 0 u y) (he : 0 < E₁) (h₀ : y 0 0 = 0)
    (hb : 5 * E₁ ≤ 13 * y u 0)
    (hv : Assay.Window l E₂ R₂ s z) (hz : 0 < z 0 6 + z 0 7)
    (hh : 2 * (z s 6 + z s 7) ≤ z 0 6 + z 0 7)
    (hd : m * T = Real.log 2) (ht : 35 * s ≤ T) : Cut.ClassGlobal k m E R := by
  have hcap : Assay.Capture j (8/5) :=
    Assay.capture_of_occupancy hw h₀ he (by norm_num) (by linarith only [hb])
  have hrem : Assay.Removal l (35 * m) :=
    ⟨E₂,R₂,s,z,hv,Or.inl ⟨hz,hh,by linarith only [hd,mul_le_mul_of_nonneg_left ht hm.le]⟩⟩
  exact fraction_pair k m E R f x hk hm.le hE hx tx hR hf hf₀ hf₁ hp
    (ha.trans (Assay.capture_bound hj hcap))
    (((Assay.removal_bound hl hl' hrem).trans hc).trans (le_add_of_nonneg_left (hk 9).le))

namespace Fraction
open Filters

def state : State := ![67/100,1/100,1/100,1/10,2554/100,1/100,925/100,1/5]

def rates : Fin 11 → ℝ :=
  ![950/67,1037,1658,1,1656,16470/2554,1,1645,2960/2479,1,35]

theorem balances : (∀ i, 0 < rates i) ∧
    Growth.PositiveSteady rates 1 1 35 state ∧
    envzCons state = ![1, 35] ∧ state 6 + state 7 = 27/100 * 35 := by
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [rates]
  · intro i
    fin_cases i <;> norm_num [state]
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [rates,state]
  · funext i
    fin_cases i <;> norm_num [envzCons,state]
  · norm_num [state]

theorem separation :
    let k := rates
    Cut.ClassGlobal k 1 1 35 ∧ k 9 < loadRate 1 1 35 (27/100) ∧
      k 9 + 2 * (k 9 + k 10) < ceiling (k 2) (k 3) (k 4) (k 7) ∧
      (let θ := min (1/2) (state 7 / (state 0 + state 7 + state 1))
       k 9 + k 10 + θ * k 9 < θ * ceiling (k 2) (k 3) (k 4) (k 7)) ∧
      ¬ (Sensor.ratio k ≤ 6/5 ∨ turnoverTest k 35 ∨ removalTest k 1 1 35 (27/100) ∨
        stockTest k 1 1 35 (27/100) ∨ fastCycle k 1 1 35 (27/100)) := by
  obtain ⟨hk,hx,tx,hf⟩ := balances
  refine ⟨fraction_pair rates 1 1 35 (27/100) state hk zero_le_one one_pos hx tx (by norm_num)
    hf (by norm_num) (by norm_num) (by norm_num) (by norm_num [Sensor.ratio,rates])
    (by norm_num [rates]),?_⟩
  norm_num [turnoverTest,removalTest,stockTest,fastCycle,stockRate,ceiling,loadRate,
    adpFraction,Sensor.ratio,rates,state,min_def,max_def]

end Fraction
end LeanTheory.CRN.Design.Critical.Damping

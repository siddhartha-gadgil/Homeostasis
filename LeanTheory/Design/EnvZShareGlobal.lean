/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZShareBudget
public import LeanTheory.Design.EnvZShareNumbers

/-! # Global stability without a measurement of sensor occupancy -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor

/-- Arbitrary sensor occupancy and catalytic removal flux. -/
theorem centered_global (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (l : Potential (freeze k x hk hx.1) (k 10))
    (z : ℝ) (hz : 0 ≤ z)
    (hupp : ∀ S, Core k m E R S →
      (m = 0 → ∀ u ∈ S, l.W u < R + E) → ∀ y ∈ S, l.L y ≤ z * E)
    (hw : Width l x E ((1 + z - 2 * z * (max 0 (x 7 - E / 2) / E)) * E))
    (hboth : z ≤ 2 ∧ l.rate * x 3 / x 4 ≤ 1 / 4 * (2 - z) *
      (m + k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0)) :
    Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have lo := mul_le_mul_of_nonneg_right hf₀ hr.le
  have hi := mul_le_mul_of_nonneg_right hf₁ hr.le
  have hc : x 5 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have hh : x 7 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  obtain ⟨ρ,Y,a,b,n,t,g⟩ := Share.cover E R (x 6) (x 4) (x 7) (hx.1 7).le hE hR
    (by linarith) (by linarith) (by linarith)
  obtain ⟨hz',htr⟩ := hboth
  obtain ⟨h₁,h₂,h₃,h₄,hs⟩ := Share.band_gain E R (x 6) (x 4) (x 7) ρ Y a b n t z
    hE (hx.1 6) (hx.1 4) hh hz hz' g
  let u := k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0
  let v := l.rate * x 3 / x 4
  have hu : 0 < u := mul_pos (mul_pos (hk 8) (div_pos
    (add_pos_of_pos_of_nonneg (hk 10) l.nonneg) (add_pos (hk 9) (hk 10)))) (hx.1 0)
  have hv : 0 ≤ v := div_nonneg (mul_nonneg l.nonneg (hx.1 3).le) (hx.1 4).le
  have hj : v / (m+u+v) ≤ 1/4*(2-z) := by
    apply (div_le_iff₀ (by positivity : 0 < m+u+v)).mpr
    apply le_trans htr
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hz'))
  apply from_endpoints k m E R ρ x hk hm hE hr hx tx l g.pool g.low g.high
    ((1+z)*E) (fun S hS hb y hy => by linarith only [hupp S hS hb y hy])
  intro Z _ _ _ _ y ty _ hy
  have hρ := g.low
  exact endpoint_share k m E R _ x hk hm hE hx tx l hj y ty _ _ _ h₁ h₂ h₃ h₄
    1.012 _ ((1+z)*E + ρ*E) ((1+z)*E + E) (by norm_num)
    (by positivity) (by positivity) hw hy hs

/-- Arbitrary sensor occupancy and catalytic removal flux. -/
theorem share_global (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hboth : l.a + l.extra ≤ 2 ∧ l.rate * x 3 / x 4 ≤ 1 / 4 * (2 - (l.a + l.extra)) *
      (m + k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0)) :
    Cut.ClassGlobal k m E R := by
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
  apply centered_global k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ l z hz _ hw hboth
  exact fun _ h _ y hy => (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le)
    y (h.nonneg _ hy) (h.totals _ hy)).2.1

/-- Arbitrary sensor occupancy and catalytic removal flux. -/
theorem alternatives (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (ha : Sensor.ratio k ≤ 2) (hd : loadRate m E R f ≤ k 9 ∨
      ceiling (k 2) (k 3) (k 4) (k 7) ≤ k 9 + 2 * (k 9 + k 10)) :
    Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have lo := mul_le_mul_of_nonneg_right hf₀ hr.le
  have hi := mul_le_mul_of_nonneg_right hf₁ hr.le
  have hc : x 5 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have hh : x 7 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  obtain ⟨l⟩ := equilibrium_potential k m E R x hk hm hx tx
    (by change Sensor.ratio k * E ≤ x 6; linarith [mul_le_mul_of_nonneg_right ha hE.le])
  let z := l.a + l.extra
  have hz : 0 ≤ z := add_nonneg (l.bounds (hk 10).le).1 (le_max_left _ _)
  have hboth : z ≤ 2 ∧ l.rate * x 3 / x 4 ≤ 1/4 * (2 - z) *
      (m + k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0) := by
    rcases hd with hd|hd
    · have hK : k 10 ≤ (freeze k x hk hx.1).K := le_add_of_nonneg_left (hk 9).le
      have hl := (l.range (hk 10).le hK x (fun i => (hx.1 i).le) tx).1
      have hn : l.rate ≤ k 9 := by
        apply le_trans _ hd
        apply (le_div_iff₀ hE).mpr
        rw [potential_rate k m E R x hk hx l tx]
        apply mul_le_mul_of_nonneg_left _ hm
        unfold Potential.W
        linarith [hx.1 7]
      have hO : (k 10 + l.rate) / (freeze k x hk hx.1).K ≤ 1 := by
        apply (div_le_one (add_pos (hk 9) (hk 10))).mpr
        linarith
      have hex : l.extra = 0 := max_eq_left (sub_nonpos.mpr hO)
      unfold z
      rw [hex,add_zero]
      exact ⟨le_trans (l.bounds (hk 10).le).2.1 ha,
        transfer k m E R x hk hm hx l ha (1/4) (by linarith)⟩
    exact budget k m E R x hk hm hx l ha hd (by linarith)
  exact share_global k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ l hboth

/-- Arbitrary sensor occupancy and catalytic removal flux. -/
theorem abundance (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (ha : Sensor.ratio k ≤ 2) (hd : loadRate m E R f ≤ k 9) :
    Cut.ClassGlobal k m E R := by
  exact alternatives k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ ha (.inl hd)

open Filters

def traceState : State := ![1/100,1/10,1/10,1/10,279/10,1/10,641/100,59/100]

def traceRates : Fin 11 → ℝ :=
  ![360,42,84,1,82,820/279,1,80,74900/641,10,100/59]

theorem trace_balances : (∀ i, 0 < traceRates i) ∧
    Growth.PositiveSteady traceRates 1 1 35 traceState ∧
    envzCons traceState = ![1,35] ∧ traceState 6 + traceState 7 = 1/5 * 35 := by
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [traceRates]
  · intro i
    fin_cases i <;> norm_num [traceState]
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [traceRates,traceState]
  · funext i
    fin_cases i <;> norm_num [envzCons,traceState]
  · norm_num [traceState]

/-- The example defeats even the variable-weight return test at any floor. -/
theorem trace_separation :
    let k := traceRates
    Cut.ClassGlobal k 1 1 35 ∧ traceState 0 = 1/100 ∧ 6 * k 10 * traceState 7 < 1 * traceState 6 ∧
      ¬ (Sensor.ratio k ≤ 6/5 ∨ turnoverTest k 35 ∨ removalTest k 1 1 35 (1/5) ∨
        stockTest k 1 1 35 (1/5) ∨ fastCycle k 1 1 35 (1/5)) ∧
      ¬ ∃ r v t p c, ReturnBound k r v t p c ∧
        2 * Sensor.ratio k * (k 0 + 1) ≤ (11 * 35 / 150 - 1) * (1 + v) := by
  obtain ⟨hk,hx,tx,hf⟩ := trace_balances
  refine ⟨abundance traceRates 1 1 35 (1/5) traceState hk zero_le_one one_pos hx tx (by norm_num)
    hf le_rfl (by norm_num) (by norm_num [Sensor.ratio,traceRates])
    (by norm_num [loadRate,traceRates]),rfl,(by norm_num [traceState,traceRates]),?_,?_⟩
  · norm_num [turnoverTest,removalTest,stockTest,fastCycle,stockRate,ceiling,loadRate,
      adpFraction,Sensor.ratio,traceRates,min_def,max_def]
  · rintro ⟨r,v,t,p,c,h,hw⟩
    have hf' := h.free
    have ha := h.atp
    norm_num [Sensor.ratio,traceRates] at hw hf' ha
    have hv : 43 ≤ v := by linarith only [hw]
    linarith only [hf',ha,h.hp,h.hc,hv,mul_le_mul_of_nonneg_right hv (zero_le_one.trans h.ht)]

def slowState : State := ![2/5,1/10,1/10,1/10,279/10,1/10,34/5,1/5]

def slowRates : Fin 11 → ℝ :=
  ![51/4,57,114,1,112,1120/279,1,110,55/34,1,20]

theorem slow_balances : (∀ i, 0 < slowRates i) ∧
    Growth.PositiveSteady slowRates 1 1 35 slowState ∧
    envzCons slowState = ![1,35] ∧ slowState 6 + slowState 7 = 1/5 * 35 := by
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [slowRates]
  · intro i
    fin_cases i <;> norm_num [slowState]
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [slowRates,slowState]
  · funext i
    fin_cases i <;> norm_num [envzCons,slowState]
  · norm_num [slowState]

/-- The example defeats even the variable-weight return test at any floor. -/
theorem slow_separation :
    let k := slowRates
    Cut.ClassGlobal k 1 1 35 ∧ k 9 < loadRate 1 1 35 (1/5) ∧
      ¬ (Sensor.ratio k ≤ 6/5 ∨ turnoverTest k 35 ∨ removalTest k 1 1 35 (1/5) ∨
        stockTest k 1 1 35 (1/5) ∨ fastCycle k 1 1 35 (1/5)) ∧
      ¬ ∃ r v t p c, ReturnBound k r v t p c ∧
        2 * Sensor.ratio k * (k 0 + 1) ≤ (11 * 35 / 150 - 1) * (1 + v) := by
  obtain ⟨hk,hx,tx,hf⟩ := slow_balances
  refine ⟨alternatives slowRates 1 1 35 (1/5) slowState hk zero_le_one one_pos hx tx (by norm_num)
    hf le_rfl (by norm_num) (by norm_num [Sensor.ratio,slowRates])
    (.inr (by norm_num [ceiling,slowRates])),(by norm_num [loadRate,slowRates]),?_,?_⟩
  · norm_num [turnoverTest,removalTest,stockTest,fastCycle,stockRate,ceiling,loadRate,
      adpFraction,Sensor.ratio,slowRates,min_def,max_def]
  · rintro ⟨r,v,t,p,c,h,hw⟩
    have hf' := h.free
    have ha := h.atp
    norm_num [Sensor.ratio,slowRates] at hw hf' ha
    have hv : 33 ≤ v := by linarith only [hw]
    linarith only [hf',ha,h.hp,h.hc,hv,mul_le_mul_of_nonneg_right hv (zero_le_one.trans h.ht)]


end LeanTheory.CRN.Design.Critical.Damping

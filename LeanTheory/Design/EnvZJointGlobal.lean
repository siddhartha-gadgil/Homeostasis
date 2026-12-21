/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZJointTransfer

/-! # A free ADP occupancy theorem independent of catalytic flux -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor Sensor.SectorEnergy Filters

/-- Growth itself supplies dissipation when catalytic removal is weak. -/
theorem occupancy (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (ha : Sensor.ratio k ≤ 2) (hd : loadRate m E R f ≤ k 9)
    (hocc : E ≤ 2 * x 0) :
    Cut.ClassGlobal k m E R := by
  rcases hm.eq_or_lt with hz|hm'
  · exact measured k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ ha hd hocc
      (by rw [← hz,zero_mul]; exact (mul_pos (hk 10) (hx.1 7)).le)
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
  have hv : l.rate * x 3 / x 4 ≤ m / 4 := by
    apply (div_le_iff₀ (hx.1 4)).mpr
    have hp : 2 * x 3 ≤ E := by linarith [hx.1 1,hx.1 2,hx.1 5,hx.1 7]
    linarith only [mul_le_mul_of_nonneg_left hp l.nonneg,hload,
      mul_le_mul_of_nonneg_left hρ hm,mul_le_mul_of_nonneg_left hr'' hm]
  have hex : l.extra = 0 := max_eq_left (sub_nonpos.mpr hO)
  have hα : l.a ≤ 2 := le_trans (l.bounds (hk 10).le).2.1 ha
  by_cases hsmall : l.a ≤ 47/30
  · have hh : E + (l.a + l.extra) * (min 1 (2 * adpFraction k m R) * E) ≤ 11*R/150 := by
      rw [hex,add_zero]
      have he' := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (min_le_left 1 (2 * adpFraction k m R)) hE.le)
        (l.bounds (hk 10).le).1
      linarith only [he',hR,mul_le_mul_of_nonneg_right hsmall hE.le]
    obtain ⟨z,hz,tz,htd,hun,hst⟩ := stock_global hk hm' hE hx (by linarith) hf hf₀ hf₁ l hh
    refine ⟨z,hz,tz,fun y hy => htd y hy.1,fun A hA h => hun A hA (fun z hz => (h z hz).1),?_⟩
    intro ε hε
    obtain ⟨r,hr₀,h⟩ := hst ε hε
    exact ⟨r,hr₀,fun y hn _ => h y hn⟩
  let B := (1+l.a)*E
  have hB : B ≤ 3*E := mul_le_mul_of_nonneg_right (by linarith) hE.le
  have hB' : 2*E ≤ B := mul_le_mul_of_nonneg_right (by linarith) hE.le
  have hcase (b : ℝ) (hb : 0 ≤ b) (hbr : x 5 + x 6 + x 7 ≤ 2*b*x 4)
      (hg : 1.012 * SectorEnergy.gain x B E (B + 1/3*E)
        (B + 12*(b*(2-l.a))*E) < 1) : Cut.ClassGlobal k m E R := by
    have hs := mul_nonneg hb (sub_nonneg.mpr hα)
    have hu := mul_pos (mul_pos (hk 8) (div_pos
      (add_pos_of_pos_of_nonneg (hk 10) l.nonneg) (add_pos (hk 9) (hk 10)))) (hx.1 0)
    have nv := div_nonneg (mul_nonneg l.nonneg (hx.1 3).le) (hx.1 4).le
    obtain ⟨w,hw,hj⟩ := joint _ _ _ _ hm' hu nv hs hv (transfer k m E R x hk hm hx l ha b hbr)
    exact certified k m E R (1/3) x hk hm hE hr hx tx l hρ (by norm_num) (by norm_num)
      B 2 _ _ 1.012 (by norm_num) (by norm_num)
      (add_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hs) hE.le)) hocc
      w _ hw hs hj (SectorEnergy.cost B E _ hE hs hB' hB) (by simp [hex,B]) hg
  have hc : x 5 ≤ E/2 := by linarith [hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have hgap := mul_le_mul_of_nonneg_right (le_of_not_ge hsmall) hE.le
  rcases le_total (f*R) (0.23*R) with h|h
  · have hr₀ : 26*E ≤ x 4 := by linarith
    apply hcase (1/6) (by norm_num) (by linarith)
    let q := B + 12*(1/6*(2-l.a))*E
    have hq : q ≤ 3.44*E := by unfold q B; linarith only [hgap,hE]
    have a : q / x 6 ≤ 0.53 := (div_le_iff₀ (hx.1 6)).mpr (by linarith)
    have d : (q + E/2 + (B + 1/3*E) + (B+E)) / x 4 ≤ 0.435 :=
      (div_le_iff₀ (hx.1 4)).mpr (by linarith)
    unfold SectorEnergy.gain
    rw [one_div (x 6),inv_mul_eq_div,one_div (x 4),inv_mul_eq_div (x 4)]
    unfold q at a d
    linarith only [a,d]
  · have hy₀ : 7.55*E ≤ x 6 := by linarith [hx.1 1,hx.1 2,hx.1 3,hx.1 5]
    apply hcase 0.23 (by norm_num) (by linarith)
    let q := B + 12*(0.23*(2-l.a))*E
    have hq : q ≤ 3.77*E := by unfold q B; linarith only [hgap,hE]
    have a : q / x 6 ≤ 0.5 := (div_le_iff₀ (hx.1 6)).mpr (by linarith)
    have d : (q + E/2 + (B + 1/3*E) + (B+E)) / x 4 ≤ 0.484 :=
      (div_le_iff₀ (hx.1 4)).mpr (by linarith)
    unfold SectorEnergy.gain
    rw [one_div (x 6),inv_mul_eq_div,one_div (x 4),inv_mul_eq_div (x 4)]
    unfold q at a d
    linarith only [a,d]

def weakRates : Fin 11 → ℝ :=
  ![36/5,42,84,1,82,820/279,1,80,14/23,10,10]


theorem weak_balances : (∀ i, 0 < weakRates i) ∧ Growth.PositiveSteady weakRates 1 1 35 point ∧
    envzCons point = ![1,35] ∧ point 6 + point 7 = 1/5 * 35 := by
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [weakRates]
  · intro i
    fin_cases i <;> norm_num [point]
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [weakRates,point]
  · funext i
    fin_cases i <;> norm_num [envzCons,point]
  · norm_num [point]

/-- The example defeats even the variable-weight return test at any floor. -/
theorem weak_separation :
    let k := weakRates
    Cut.ClassGlobal k 1 1 35 ∧ 6 * k 10 * point 7 < 1 * point 6 ∧
      ¬ (Sensor.ratio k ≤ 6/5 ∨ turnoverTest k 35 ∨ removalTest k 1 1 35 (1/5) ∨
        stockTest k 1 1 35 (1/5) ∨ fastCycle k 1 1 35 (1/5)) ∧
      ¬ ∃ r v t p c, ReturnBound k r v t p c ∧
        2 * Sensor.ratio k * (k 0 + 1) ≤ (11 * 35 / 150 - 1) * (1 + v) := by
  obtain ⟨hk,hx,tx,hf⟩ := weak_balances
  refine ⟨occupancy weakRates 1 1 35 (1/5) point hk zero_le_one one_pos hx tx (by norm_num)
    hf le_rfl (by norm_num) (by norm_num [Sensor.ratio,weakRates])
    (by norm_num [loadRate,weakRates]) (by norm_num [point]),(by norm_num [point,weakRates]),?_,?_⟩
  · norm_num [turnoverTest,removalTest,stockTest,fastCycle,stockRate,ceiling,loadRate,
      adpFraction,Sensor.ratio,weakRates,min_def,max_def]
  · rintro ⟨r,v,t,p,c,h,hw⟩
    have hf' := h.free
    have ha := h.atp
    norm_num [Sensor.ratio,weakRates] at hw hf' ha
    have hv : 19 ≤ v := by linarith only [hw]
    linarith only [hf',ha,h.hp,h.hc,hv,mul_le_mul_of_nonneg_right hv (zero_le_one.trans h.ht)]

end LeanTheory.CRN.Design.Critical.Damping

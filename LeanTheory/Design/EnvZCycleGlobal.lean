/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCycleBalance

/-! # Global stability from residence times without an ADP capture measurement -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor

/-- Rates and measured totals suffice to evaluate this test. -/
def timeTest (k : Fin 11 → ℝ) (E R f c G : ℝ) : Prop :=
  let K := k 9 + k 10
  let H := k 8 * (f * R)
  let T := (k 2 + k 3 + k 4) / (k 2 * k 4) + 1 / k 7
  let W := (k 7 + k 6) / (k 7 * (k 5 * ((1-f)*R-E)))
  let P := H * k 10 / (k 0 * K)
  let S := (K + H) / (k 0 * K)
  c * (S + P * W) + P * T + G ≤ 2 * T

/-- A lower estimate on the time per productive turnover allows slower dissociation. -/
def exitTest (k : Fin 11 → ℝ) (R f G : ℝ) : Prop :=
  let T := (k 2 + k 3 + k 4) / (k 2 * k 4) + 1 / k 7
  let W := (k 7 + k 6) / (k 7 * (k 5 * ((1-f)*R)))
  1 ≤ k 9 * (T + W) + (k 9 + k 10) * G

theorem cycle_global (k : Fin 11 → ℝ) (m E R f c G : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hc : 0 ≤ c) (hg : 0 ≤ G) (hβ : 1 ≤ 2 * (1 / Sensor.ratio k) + c)
    (hd : loadRate m E R f ≤ k 9 ∨ exitTest k R f G) (h : timeTest k E R f c G) :
    Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have lo := mul_le_mul_of_nonneg_right hf₀ hr.le
  have hi := mul_le_mul_of_nonneg_right hf₁ hr.le
  have hc' : x 5 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have hh : x 7 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  let q := freeze k x hk hx.1
  let S := (q.K + q.H) / (q.A * q.K)
  let P := q.H * k 10 / (q.A * q.K)
  let W := waiting q
  let T := cycle q
  have hT : 0 < T := add_pos (div_pos (add_pos (add_pos q.hC q.hD) q.hF)
    (mul_pos q.hC q.hF)) (one_div_pos.mpr q.hJ)
  have hW : 0 ≤ W := (div_pos (add_pos q.hJ q.hI) (mul_pos q.hJ q.hg)).le
  have hS : 0 ≤ S := (div_pos (add_pos q.hK q.hH) (mul_pos q.hA q.hK)).le
  have hP : 0 ≤ P := (div_pos (mul_pos q.hH (hk 10)) (mul_pos q.hA q.hK)).le
  have hb : 0 ≤ 1 / competition q := (one_div_pos.mpr (div_pos (mul_pos q.hC q.hF)
    (mul_pos q.hB (add_pos q.hD q.hF)))).le
  have htest : c * (S + P * W) + P * T + G ≤ 2 * T := by
    let H := k 8 * (f * R)
    have hH : q.H ≤ H := mul_le_mul_of_nonneg_left (by linarith [hx.1 7]) (hk 8).le
    have hp := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hH (hk 10).le)
      (mul_pos q.hA q.hK).le
    have hs := div_le_div_of_nonneg_right (add_le_add (le_refl q.K) hH) (mul_pos q.hA q.hK).le
    have hf' : 0 < (1-f)*R-E := by linarith
    have hw : W ≤ (q.J+q.I)/(q.J*(k 5*((1-f)*R-E))) := by
      apply div_le_div_of_nonneg_left (add_pos q.hJ q.hI).le
        (mul_pos q.hJ (mul_pos (hk 5) hf'))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (show (1-f)*R-E ≤ x 4 by linarith) (hk 5).le) q.hJ.le
    exact le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add hs (mul_le_mul hp hw hW (hP.trans hp))) hc)
      (mul_le_mul_of_nonneg_right hp hT.le)) le_rfl) h
  have hn : Nonempty (Potential q (k 10)) := by
    by_cases ha : competition q ≤ 2
    · apply equilibrium_potential k m E R x hk hm hx tx
      linarith [mul_le_mul_of_nonneg_right ha hE.le]
    apply potential_exists
    have hp : P ≤ 2 := by
      apply le_of_mul_le_mul_right _ hT
      linarith only [htest,hg,mul_nonneg hc (add_nonneg hS (mul_nonneg hP hW))]
    have hl := (div_le_iff₀ (mul_pos q.hA q.hK)).mp (hp.trans (le_of_not_ge ha))
    rw [← mul_div_assoc,div_le_iff₀ q.hK]
    linarith only [hl]
  obtain ⟨l⟩ := hn
  obtain ⟨hw,hacc,hadp⟩ := accounting l
  have hex : l.extra ≤ l.rate * G := by
    apply max_le (mul_nonneg l.nonneg hg)
    rw [sub_le_iff_le_add,div_le_iff₀ q.hK]
    change k 10 + l.rate ≤ (l.rate * G + 1) * (k 9 + k 10)
    rcases hd with hd|hd
    · have hl := (l.range (hk 10).le (show k 10 ≤ q.K from le_add_of_nonneg_left
        (hk 9).le) x (fun i => (hx.1 i).le) tx).1
      have hrate : l.rate ≤ k 9 := by
        apply le_trans _ hd
        apply (le_div_iff₀ hE).mpr
        rw [potential_rate k m E R x hk hx l tx]
        apply mul_le_mul_of_nonneg_left _ hm
        unfold Potential.W
        linarith [hx.1 7]
      linarith only [hrate,mul_nonneg (mul_nonneg l.nonneg hg) (add_pos (hk 9) (hk 10)).le]
    have hw' : (q.J+q.I)/(q.J*(k 5*((1-f)*R))) ≤ W := by
      apply div_le_div_of_nonneg_left (add_pos q.hJ q.hI).le (mul_pos q.hJ q.hg)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (show x 4 ≤ (1-f)*R by linarith [hx.1 5]) (hk 5).le) q.hJ.le
    have hlim : 1 ≤ k 9 * (T+W) + (k 9+k 10)*G :=
      le_trans hd (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw') (hk 9).le) le_rfl)
    have hcap : l.rate * (T+W) ≤ 1 := by
      change l.rate * (T+W) + 1 / competition q * l.a = 1 at hacc
      linarith only [hacc,mul_nonneg hb (l.bounds (hk 10).le).1]
    linarith only [mul_le_mul_of_nonneg_left hlim l.nonneg,mul_le_mul_of_nonneg_left hcap (hk 9).le]
  have hwidth := time_bound T W S P G c _ _ _ _ hT hW hS hP hg hb hβ htest hex hacc hadp
  apply share_global k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ l
  apply share_of_width k m E R x hk hm hx l (l.a + l.extra) _ (by linarith)
  change l.a + l.extra + 2 * (1 + l.p - l.rate / q.J) ≤ 2
  rw [hw]
  exact hwidth

/-- The conservative time comparison does not use ADP binding, dilution,
or a measurement of sensor occupancy. -/
theorem capture_independent (k : Fin 11 → ℝ) (m E R f G : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hg : 0 ≤ G) (hd : exitTest k R f G) (h : timeTest k E R f 1 G) :
    Cut.ClassGlobal k m E R := by
  have ha : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  exact cycle_global k m E R f 1 G x hk hm hE hx tx hR hf hf₀ hf₁ zero_le_one hg
    (le_add_of_nonneg_left (by positivity)) (.inr hd) h

end LeanTheory.CRN.Design.Critical.Damping

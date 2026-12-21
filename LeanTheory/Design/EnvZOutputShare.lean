/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZScaledFamily

/-! # Stability from the closed and growing outputs -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor

/-- The potential equation on the ADP branch bounds the excess
coefficient by the ratio of outputs, retaining the transfer weight. -/
theorem output_excess (k : Fin 11 → ℝ) (m E R : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hx : Growth.PositiveSteady k m E R x)
    (l : Potential (freeze k x hk hx.1) (k 10)) {d : ℝ} (hd : 0 ≤ d)
    (ha : l.a ≤ Sensor.ratio k * d) (hd' : d ≤ 1) {B : ℝ}
    (hb : k 0 * Sensor.ratio k ≤ (1 + B) * (k 8 * x 6)) (hB : 0 ≤ B) :
    l.extra ≤ B * d := by
  have hp := mul_pos (hk 8) (hx.1 6)
  apply max_le (mul_nonneg hB hd)
  apply le_of_mul_le_mul_left _ hp
  have he := l.adp
  change k 0 * l.a = l.rate +
    k 8 * x 6 * ((k 10 + l.rate) / (freeze k x hk hx.1).K) at he
  linarith only [he,l.nonneg,mul_le_mul_of_nonneg_left ha (hk 0).le,
    mul_le_mul_of_nonneg_right hb hd,mul_le_mul_of_nonneg_left hd' hp.le]

theorem output_budget (k : Fin 11 → ℝ) (m E R S : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hs : 0 < S)
    (hx : Growth.PositiveSteady k m E R x) (l : Potential (freeze k x hk hx.1) (k 10))
    {B Z : ℝ} (hZ : 2 ≤ Z) (hB : 0 ≤ B)
    (ha : (Sensor.ratio k + B) * E ≤ Z * S)
    (hb : k 0 * Sensor.ratio k ≤ (1 + B) * (k 8 * x 6))
    (hr : x 5 + x 6 + x 7 ≤ 2 * (1 / 4) * x 4) :
    let z := (l.a + l.extra) * E / S
    let u := k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0
    let v := l.rate * x 3 / x 4
    z ≤ Z ∧ v / (m + u + v) ≤ 1 / 4 * (Z - z) := by
  intro z u v
  let q := freeze k x hk hx.1
  let w := 1 + l.p - l.rate / k 7
  have hα : 0 < competition q := div_pos (mul_pos q.hC q.hF) (mul_pos q.hB (add_pos q.hD q.hF))
  obtain ⟨hw,ht,_⟩ := accounting l
  have hw' : 0 ≤ w := le_trans (mul_nonneg l.nonneg
    (div_pos (add_pos q.hJ q.hI) (mul_pos q.hJ q.hg)).le) hw.ge
  have hc : 0 ≤ cycle q := (add_pos (div_pos (add_pos (add_pos q.hC q.hD) q.hF)
    (mul_pos q.hC q.hF)) (one_div_pos.mpr q.hJ)).le
  have hl : l.a ≤ competition q * (1 - w) := by
    have hu : 1 / competition q * l.a ≤ 1 - (1 + l.p - l.rate / q.J) := by
      linarith only [hw,ht,mul_nonneg l.nonneg hc]
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hα] at hu
    rw [mul_comm]
    exact hu
  have hn : 0 ≤ 1 - w := nonneg_of_mul_nonneg_right
    ((l.bounds (hk 10).le).1.trans hl) hα
  have he := output_excess k m E R x hk hx l hn hl (by linarith only [hw']) hb hB
  have hz : z ≤ Z * (1 - w) + 0 := by
    apply (div_le_iff₀ hs).mpr
    change Sensor.ratio k * (1 - w) ≥ l.a at hl
    linarith only [mul_le_mul_of_nonneg_right he hE.le,
      mul_le_mul_of_nonneg_right hl hE.le,mul_le_mul_of_nonneg_right ha hn]
  have hd : Allowance Z Z 0 := ⟨le_rfl,by simp,Or.inl hZ⟩
  have hg : 0 < Z := by linarith only [hZ]
  obtain ⟨hz',hc'⟩ := scaled_cost hg hw' hz hd
  have hu : 0 < u := mul_pos (mul_pos (hk 8) (div_pos
    (add_pos_of_pos_of_nonneg (hk 10) l.nonneg) (add_pos (hk 9) (hk 10)))) (hx.1 0)
  have hv : 0 ≤ v := div_nonneg (mul_nonneg l.nonneg (hx.1 3).le) (hx.1 4).le
  have hb := (share_of_width k m E R x hk hm hx l (2 - 2 * w)
    (by unfold w; linarith) hr).2
  exact ⟨hz',(fraction_share hw' (add_pos_of_nonneg_of_pos hm hu) hv hb).trans hc'⟩



theorem output_global (k : Fin 11 → ℝ) (m E R E₀ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (he : E ≤ E₀) {Z B : ℝ}
    (hg : ∃ ρ Y a b n t, ScaledShare.Band Z E₀ R (x 6) (x 4) (x 7) ρ Y a b n t)
    (hs : Z * E₀ ≤ x 6) (hp : x 5 + x 6 + x 7 ≤ 2 * (1 / 4) * x 4)
    (hZ : 2 ≤ Z) (hB : 0 ≤ B)
    (ha : (Sensor.ratio k + B) * E ≤ Z * E₀)
    (hb : k 0 * Sensor.ratio k ≤ (1 + B) * (k 8 * x 6)) :
    Cut.ClassGlobal k m E R := by
  have h₀ := hE.trans_le he
  obtain ⟨l⟩ := equilibrium_potential k m E R x hk hm hx tx
    (by change Sensor.ratio k * E ≤ x 6; linarith only [ha,hs,mul_nonneg hB hE.le])
  exact scaled_endpoints k m E R E₀ Z x hk hm hE hr hx tx he hg l
    (output_budget k m E R E₀ x hk hm hE h₀ hx l hZ hB ha hb hp)

end LeanTheory.CRN.Design.Critical.Damping

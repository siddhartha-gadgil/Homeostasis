/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZScaledWidth

/-! # A scaled tradeoff for nucleotide competition and chemical residence -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor

/-- The linear case uses the slope at zero. The second alternative
keeps the full transfer denominator. -/
structure Allowance (Z G L : ℝ) : Prop where
  low : 0 ≤ L
  total : G + L ≤ Z
  shape : 2 ≤ G ∨ (4 + L - Z - G) ^ 2 ≤ 8 * G * (Z - G - L)

theorem scaled_cost {G L Z w z : ℝ} (hg : 0 < G) (hw : 0 ≤ w)
    (hz : z ≤ G * (1 - w) + L) (hd : Allowance Z G L) :
    z ≤ Z ∧ w / (2 + w) ≤ 1 / 4 * (Z - z) := by
  have hp : 0 < 2 + w := by linarith only [hw]
  have ht : w / (2 + w) ≤ 1 / 4 * (Z - z) := by
    rw [div_le_iff₀ hp]
    rcases hd.shape with h|h
    · have hh : 2 * w ≤ Z - z := by
        linarith only [hd.total,hz,mul_le_mul_of_nonneg_right h hw]
      linarith only [hh,mul_le_mul_of_nonneg_right hh hw,sq_nonneg w]
    apply le_of_mul_le_mul_left _ hg
    linarith only [h,sq_nonneg (2 * G * w - (4 + L - Z - G)),
      mul_le_mul_of_nonneg_left hz (mul_pos hg hp).le]
  exact ⟨by linarith only [ht,div_nonneg hw hp.le],ht⟩

theorem scaled_budget (k : Fin 11 → ℝ) (m E R S : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hs : 0 < S)
    (hx : Growth.PositiveSteady k m E R x) (l : Potential (freeze k x hk hx.1) (k 10))
    {G L Z : ℝ} (ha : Sensor.ratio k * E ≤ G * S) (he : l.extra * E ≤ L * S)
    (hd : Allowance Z G L)
    (hr : x 5 + x 6 + x 7 ≤ 2 * (1 / 4) * x 4) :
    let z := (l.a + l.extra) * E / S
    let u := k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0
    let v := l.rate * x 3 / x 4
    z ≤ Z ∧ v / (m + u + v) ≤ 1 / 4 * (Z - z) := by
  intro z u v
  let q := freeze k x hk hx.1
  let w := 1 + l.p - l.rate / k 7
  have hα : 0 < competition q := div_pos (mul_pos q.hC q.hF) (mul_pos q.hB (add_pos q.hD q.hF))
  have hg := pos_of_mul_pos_left ((mul_pos hα hE).trans_le ha) hs.le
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
  have hz : z ≤ G * (1 - w) + L := by
    apply (div_le_iff₀ hs).mpr
    change competition q * E ≤ G * S at ha
    linarith only [he,mul_le_mul_of_nonneg_right hl hE.le,mul_le_mul_of_nonneg_right ha hn]
  obtain ⟨hz',hc'⟩ := scaled_cost hg hw' hz hd
  have hu : 0 < u := mul_pos (mul_pos (hk 8) (div_pos
    (add_pos_of_pos_of_nonneg (hk 10) l.nonneg) (add_pos (hk 9) (hk 10)))) (hx.1 0)
  have hv : 0 ≤ v := div_nonneg (mul_nonneg l.nonneg (hx.1 3).le) (hx.1 4).le
  have hb := (share_of_width k m E R x hk hm hx l (2 - 2 * w)
    (by unfold w; linarith) hr).2
  exact ⟨hz',(fraction_share hw' (add_pos_of_nonneg_of_pos hm hu) hv hb).trans hc'⟩



/-- E₀ is a comparison scale. The actual sensor total can be arbitrarily
small compared with it. -/
theorem scaled_global (k : Fin 11 → ℝ) (m E R E₀ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (he : E ≤ E₀) {Z G L : ℝ}
    (hg : ∃ ρ Y a b n t, ScaledShare.Band Z E₀ R (x 6) (x 4) (x 7) ρ Y a b n t)
    (hs : Z * E₀ ≤ x 6) (hp : x 5 + x 6 + x 7 ≤ 2 * (1 / 4) * x 4)
    (ha : Sensor.ratio k * E ≤ G * E₀)
    (hb : m * (x 6 + E) ≤ k 9 * E + L * E₀ * (k 9 + k 10))
    (hd : Allowance Z G L) : Cut.ClassGlobal k m E R := by
  have h₀ := hE.trans_le he
  obtain ⟨l⟩ := equilibrium_potential k m E R x hk hm hx tx
    (ha.trans ((mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right hd.low).trans hd.total) h₀.le).trans hs))
  have hl := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) x
    (fun i => (hx.1 i).le) tx).1
  have hrate : l.rate * E ≤ m * (x 6 + E) := by
    rw [potential_rate k m E R x hk hx l tx]
    exact mul_le_mul_of_nonneg_left (by unfold Potential.W; linarith) hm
  have hcost : l.extra * E ≤ L * E₀ := by
    unfold Potential.extra
    rw [mul_comm _ E,mul_max_of_nonneg _ _ hE.le,mul_zero,mul_comm E]
    apply max_le (mul_nonneg hd.low h₀.le)
    rw [sub_mul,div_mul_eq_mul_div,sub_le_iff_le_add]
    apply (div_le_iff₀ (freeze k x hk hx.1).hK).mpr
    change (k 10 + l.rate) * E ≤ (L * E₀ + 1 * E) * (k 9 + k 10)
    linarith only [hrate,hb]
  exact scaled_endpoints k m E R E₀ Z x hk hm hE hr hx tx he hg l
    (scaled_budget k m E R E₀ x hk hm hE h₀ hx l ha hcost hd hp)

end LeanTheory.CRN.Design.Critical.Damping

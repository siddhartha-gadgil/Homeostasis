/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZStockPeak

/-! # Joint control of ADP occupancy and transfer residence -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor Filters

def productive (k : Fin 11 → ℝ) := k 2 * k 4 / (k 3 + k 4)

/-- Effective productive ATP capture multiplied by the cycle time is at least one. -/
theorem base_time (k : Fin 11 → ℝ) (x : State) (hk : ∀ i, 0 < k i)
    (hx : ∀ i, 0 < x i) :
    1 ≤ productive k * cycle (freeze k x hk hx) := by
  have hc := hk 2
  have hd := hk 3
  have hf := hk 4
  have hj := hk 7
  simp only [productive,cycle,freeze]
  field_simp
  linarith only [mul_pos hc hj,mul_pos hc hf]

/-- When only a small fraction of the sensor can occupy the ADP branch,
the effective width scales with this fraction. -/
theorem stock_time (k : Fin 11 → ℝ) (m E R f Y σ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hy : x 6 ≤ Y) (hσ : adpFraction k m Y ≤ σ) (hs : σ ≤ 1 / 2)
    (ha : σ * Sensor.ratio k ≤ 1)
    (hd : loadRate m E R f ≤ k 9 ∨ σ ≤ (k 9 + k 10 + σ * k 9) * cycle (freeze k x hk hx.1)) :
    Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have lo := mul_le_mul_of_nonneg_right hf₀ hr.le
  have hi := mul_le_mul_of_nonneg_right hf₁ hr.le
  have hc : x 5 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have hh : x 7 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  have stock := (adp_stock_at hk hm ((hx.1 6).trans_le hy)
    (fun v (hv : v ∈ ({x} : Set State)) => by rw [show v = x from hv]; exact hy)
    (stationary_core hx tx) (show x ∈ ({x} : Set State)
    from rfl)).trans (mul_le_mul_of_nonneg_right hσ hE.le)
  have hpos : 0 ≤ σ := nonneg_of_mul_nonneg_left
    (le_trans (add_pos (hx.1 0) (hx.1 7)).le stock) hE
  have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have hsign : Sensor.ratio k * (x 0 + x 7) ≤ x 6 := by
    linarith only [mul_le_mul_of_nonneg_left stock hα.le,mul_le_mul_of_nonneg_right ha hE.le,
      lo,hf,hR,hh,hE]
  obtain ⟨l⟩ := occupied_potential k m E R x hk hm hx hsign
  let q := freeze k x hk hx.1
  obtain ⟨hw,htime,_⟩ := accounting l
  have hβ : σ ≤ 1 / competition q := (le_div_iff₀ hα).mpr ha
  have hl := (l.bounds (hk 10).le).1
  have hcap : l.rate * cycle q ≤ 1 := by
    have hw' : 0 ≤ waiting q := (div_pos (add_pos q.hJ q.hI) (mul_pos q.hJ q.hg)).le
    change l.rate * (cycle q + waiting q) + 1 / competition q * l.a = 1 at htime
    linarith only [htime,mul_nonneg l.nonneg hw',mul_nonneg (hpos.trans hβ) hl]
  have hcost : σ * l.extra ≤ l.rate * cycle q := by
    have hT : 0 ≤ cycle q := (add_pos (div_pos (add_pos (add_pos q.hC q.hD) q.hF)
      (mul_pos q.hC q.hF)) (one_div_pos.mpr q.hJ)).le
    rcases hd with hd|hd
    · have hn : l.rate ≤ k 9 := by
        apply le_trans _ hd
        apply (le_div_iff₀ hE).mpr
        rw [potential_rate k m E R x hk hx l tx]
        apply mul_le_mul_of_nonneg_left _ hm
        have hL := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) x
          (fun i => (hx.1 i).le) tx).1
        unfold Potential.W
        linarith [hx.1 7]
      have hO : (k 10 + l.rate) / q.K ≤ 1 := by
        apply (div_le_one (add_pos (hk 9) (hk 10))).mpr
        linarith
      rw [show l.extra = 0 from max_eq_left (sub_nonpos.mpr hO),mul_zero]
      exact mul_nonneg l.nonneg hT
    unfold Potential.extra
    rw [mul_max_of_nonneg _ _ hpos,mul_zero]
    apply max_le (mul_nonneg l.nonneg hT)
    rw [mul_sub,mul_one,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ q.hK]
    change σ * (k 10 + l.rate) ≤ (l.rate * cycle q + σ) * (k 9 + k 10)
    linarith only [mul_le_mul_of_nonneg_left hd l.nonneg,
      mul_le_mul_of_nonneg_left hcap (mul_nonneg hpos (hk 9).le)]
  let z := 2 * σ * (l.a + l.extra)
  have hgap : z + 2 * (1 + l.p - l.rate / k 7) ≤ 2 := by
    change z + 2 * (1 + l.p - l.rate / q.J) ≤ 2
    rw [hw]
    change l.rate * (cycle q + waiting q) + 1 / competition q * l.a = 1 at htime
    unfold z
    linarith only [hcost,htime,mul_le_mul_of_nonneg_right hβ hl]
  have hn : 0 ≤ l.a + l.extra := add_nonneg hl (le_max_left _ _)
  have hz : 0 ≤ z := by unfold z; positivity
  apply centered_global k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ l z hz _ _
    (share_of_width k m E R x hk hm hx l z hgap (by linarith))
  · intro S hS hb y hy'
    have hw' : 0 ≤ 1 + l.p - l.rate / k 7 := by
      change 0 ≤ 1 + l.p - l.rate / q.J
      rw [hw]
      exact mul_nonneg l.nonneg (div_pos (add_pos q.hJ q.hI) (mul_pos q.hJ q.hg)).le
    have hcost' : σ * (l.a + l.extra) ≤ 1 := by unfold z at hgap; linarith only [hgap,hw']
    exact (stock_peak k m E R Y σ x hk hm hE hx tx l hy (by linarith)
      (by linarith [hx.1 7]) hσ hcost' S hS hb y hy').2
  · right; left; left
    have h₇ : x 7 - E/2 ≤ 0 := by
      linarith only [stock,mul_le_mul_of_nonneg_right hs hE.le,hx.1 0]
    rw [max_eq_left h₇,zero_div,mul_zero,sub_zero]
    unfold z
    linarith only [mul_le_mul_of_nonneg_left stock hn]

/-- When only a small fraction of the sensor can occupy the ADP branch,
the effective width scales with this fraction. -/
theorem local_stock (k : Fin 11 → ℝ) (m E R f Y σ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hy : x 6 ≤ Y) (hσ : adpFraction k m Y ≤ σ) (hs : σ ≤ 1 / 2)
    (ha : σ * Sensor.ratio k ≤ 1)
    (hd : loadRate m E R f ≤ k 9 ∨ σ * productive k ≤ k 9 + k 10 + σ * k 9) :
    Cut.ClassGlobal k m E R := by
  apply stock_time k m E R f Y σ x hk hm hE hx tx hR hf hf₀ hf₁ hy hσ hs ha
  apply hd.imp_right
  intro h
  have hpos : 0 ≤ σ := by
    apply le_trans _ hσ
    have := hk 0
    have := hk 1
    have := hk 8
    have := hk 9
    have := hk 10
    have := (hx.1 6).trans_le hy
    unfold adpFraction
    positivity
  let q := freeze k x hk hx.1
  have hT : 0 ≤ cycle q := (add_pos (div_pos (add_pos (add_pos q.hC q.hD) q.hF)
    (mul_pos q.hC q.hF)) (one_div_pos.mpr q.hJ)).le
  change σ ≤ (k 9 + k 10 + σ * k 9) * cycle q
  have ht' : 1 ≤ productive k * cycle q := base_time k x hk hx.1
  linarith only [mul_le_mul_of_nonneg_left ht' hpos,mul_le_mul_of_nonneg_right h hT]

/-- When only a small fraction of the sensor can occupy the ADP branch,
the effective width scales with this fraction. -/
theorem restricted_stock (k : Fin 11 → ℝ) (m E R f σ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hσ : adpFraction k m R ≤ σ) (hs : σ ≤ 1 / 2)
    (ha : σ * Sensor.ratio k ≤ 1)
    (hd : loadRate m E R f ≤ k 9 ∨ σ * productive k ≤ k 9 + k 10 + σ * k 9) :
    Cut.ClassGlobal k m E R := by
  exact local_stock k m E R f R σ x hk hm hE hx tx hR hf hf₀ hf₁
    (by have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
        linarith [hx.1 4,hx.1 5,hx.1 7]) hσ hs ha hd

/-- ADP capture, release and growth contribute to the effective rate. -/
theorem local_effective (k : Fin 11 → ℝ) (m E R f Y : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hy : x 6 ≤ Y) (ha : productive k ≤ k 1 + m + k 0 * (k 9 + k 10 + m) /
      (k 9 + k 10 + m + k 8 * Y))
    (hd : loadRate m E R f ≤ k 9 ∨ productive k ≤ k 9 + 2 * (k 9 + k 10)) :
    Cut.ClassGlobal k m E R := by
  have hr := (hx.1 6).trans_le hy
  have hA := hk 0
  have hB := hk 1
  have hC := hk 2
  have hD := hk 3
  have hF := hk 4
  have hJ := hk 7
  have hH := hk 8
  have hN := hk 9
  have hO := hk 10
  have hν : ceiling (k 2) (k 3) (k 4) (k 7) ≤ productive k := by
    unfold ceiling productive
    field_simp
    linarith only [mul_pos hC hJ,mul_pos hC hF]
  rcases le_total (Sensor.ratio k) 2 with h|h
  · exact alternatives k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ h
      (hd.imp_right (fun t => hν.trans t))
  let σ := adpFraction k m Y
  have hs : 0 ≤ σ := by unfold σ adpFraction; positivity
  have hσα : σ * Sensor.ratio k ≤ 1 := by
    unfold σ adpFraction Sensor.ratio
    unfold productive at ha
    field_simp at ha ⊢
    linarith only [ha]
  have hσ : σ ≤ 1/2 := by linarith only [hσα,mul_le_mul_of_nonneg_left h hs]
  apply local_stock k m E R f Y σ x hk hm hE hx tx hR hf hf₀ hf₁ hy le_rfl hσ hσα
  apply hd.imp_right
  intro hp
  linarith only [mul_le_mul_of_nonneg_left hp hs,
    mul_le_mul_of_nonneg_right hσ (add_pos hN hO).le]

/-- ADP capture, release and growth contribute to the effective rate. -/
theorem effective (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (ha : productive k ≤ k 1 + m + k 0 * (k 9 + k 10 + m) /
      (k 9 + k 10 + m + k 8 * R))
    (hd : loadRate m E R f ≤ k 9 ∨ productive k ≤ k 9 + 2 * (k 9 + k 10)) :
    Cut.ClassGlobal k m E R := by
  exact local_effective k m E R f R x hk hm hE hx tx hR hf hf₀ hf₁
    (by have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
        linarith [hx.1 4,hx.1 5,hx.1 7]) ha hd

/-- No ADP capture, transfer or growth rate occurs in these kinetic tests. -/
theorem local_release (k : Fin 11 → ℝ) (m E R f Y : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hy : x 6 ≤ Y) (ha : productive k ≤ k 0 * (k 9 + k 10) / (k 9 + k 10 + k 8 * Y))
    (hd : productive k ≤ k 9 + 2 * (k 9 + k 10)) :
    Cut.ClassGlobal k m E R := by
  have hr := (hx.1 6).trans_le hy
  have hK := add_pos (hk 9) (hk 10)
  have hH := mul_pos (hk 8) hr
  apply local_effective k m E R f Y x hk hm hE hx tx hR hf hf₀ hf₁ hy _ (.inr hd)
  apply le_trans ha
  apply le_trans _ (le_add_of_nonneg_left (add_nonneg (hk 1).le hm))
  rw [div_le_div_iff₀ (add_pos hK hH) (add_pos (add_pos_of_pos_of_nonneg hK hm) hH)]
  linarith only [mul_nonneg (mul_nonneg (hk 0).le hm) hH.le]

/-- No ADP capture, transfer or growth rate occurs in these kinetic tests. -/
theorem no_transfer_data (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (ha : productive k ≤ k 0 * (k 9 + k 10) / (k 9 + k 10 + k 8 * R))
    (hd : productive k ≤ k 9 + 2 * (k 9 + k 10)) :
    Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith
  have hK := add_pos (hk 9) (hk 10)
  have hH := mul_pos (hk 8) hr
  apply effective k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ _ (.inr hd)
  apply le_trans ha
  apply le_trans _ (le_add_of_nonneg_left (add_nonneg (hk 1).le hm))
  rw [div_le_div_iff₀ (add_pos hK hH) (add_pos (add_pos_of_pos_of_nonneg hK hm) hH)]
  linarith only [mul_nonneg (mul_nonneg (hk 0).le hm) hH.le]

end LeanTheory.CRN.Design.Critical.Damping

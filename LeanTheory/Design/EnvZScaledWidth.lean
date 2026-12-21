/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZScaledShare

/-! # Concentration estimates relative to the regulator pool -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor

/-- Replacing the sensor scale by a larger concentration in the gain
costs only nonnegative multiples of the difference. -/
theorem enlarge_gain {a b n j B E S U V : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : 0 ≤ j)
    (he : E ≤ S) :
    loopGain a b n j B E U V ≤ loopGain a b n j B S U V := by
  unfold loopGain
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg ha hj),
    mul_le_mul_of_nonneg_left he hb]

theorem scaled_width {q : Chain} {O E S : ℝ} {x : State} (l : Potential q O)
    (ho : 0 ≤ O) (ha : 0 ≤ x 0) (hs : 0 < S) (he : E ≤ S)
    {z : ℝ} (hz : z * S = (l.a + l.extra) * E) :
    Width l x E ((1 + z - 2 * z * (max 0 (x 7 - S / 2) / S)) * S) := by
  have hl := (l.bounds ho).1
  have hn := add_nonneg hl (show 0 ≤ l.extra from le_max_left _ _)
  have ht : z ≤ l.a + l.extra := le_of_mul_le_mul_right
    (hz.le.trans (mul_le_mul_of_nonneg_left he hn)) hs
  rcases le_total (x 7 - S/2) 0 with h|h
  · left
    rw [max_eq_left h,zero_div,mul_zero,sub_zero]
    linarith only [he,hz]
  right; right
  rw [max_eq_right h,sub_mul,mul_assoc (2*z),div_mul_cancel₀ _ hs.ne']
  linarith only [he,hz,mul_le_mul_of_nonneg_right ht h,
    mul_le_mul_of_nonneg_left he hn,mul_nonneg hl ha]

theorem scaled_endpoints (k : Fin 11 → ℝ) (m E R S Z : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (he : E ≤ S) (hg : ∃ ρ Y a b n t, ScaledShare.Band Z S R (x 6) (x 4) (x 7) ρ Y a b n t)
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hboth : let z := (l.a + l.extra) * E / S
             let u := k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0
             let v := l.rate * x 3 / x 4
             z ≤ Z ∧ v / (m + u + v) ≤ 1 / 4 * (Z - z)) :
    Cut.ClassGlobal k m E R := by
  have hs := hE.trans_le he
  let z := (l.a + l.extra) * E / S
  have hz : 0 ≤ z := div_nonneg (mul_nonneg
    (add_nonneg (l.bounds (hk 10).le).1 (le_max_left _ _)) hE.le) hs.le
  have hid : z * S = (l.a + l.extra) * E := div_mul_cancel₀ _ hs.ne'
  have hh : x 7 ≤ S := by
    have ht : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
    linarith only [he,ht,hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  obtain ⟨ρ,Y,a,b,n,t,g⟩ := hg
  obtain ⟨hz',hj⟩ := hboth
  obtain ⟨h₁,h₂,h₃,h₄,hgain⟩ := ScaledShare.band_gain Z S R (x 6) (x 4) (x 7) ρ Y a b n t z
    hs (hx.1 6) (hx.1 4) hh hz hz' g
  apply from_endpoints k m E R ρ x hk hm hE hr hx tx l
    (by linarith only [g.pool,he]) g.low g.high ((1+z)*S)
  · intro T hT _ y hy
    have hu := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le)
      y (hT.nonneg _ hy) (hT.totals _ hy)).2.1
    linarith only [hu,hid,he]
  intro Y' _ _ _ _ y ty _ hy
  have hw := scaled_width l (hk 10).le (hx.1 0).le hs he hid
  have hρ := g.low
  apply endpoint_share k m E R _ x hk hm hE hx tx l hj y ty _ _ _ h₁ h₂ h₃ h₄
    1.012 _ ((1+z)*S + ρ*S) ((1+z)*S + S) (by norm_num)
    (by positivity) (by positivity) hw
  · intro i
    obtain ⟨hy₁,hy₂⟩ := hy i
    exact ⟨hy₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hρ)),
      hy₂.trans (add_le_add le_rfl he)⟩
  apply lt_of_le_of_lt _ hgain
  exact mul_le_mul_of_nonneg_left (enlarge_gain ((one_div_pos.mpr (hx.1 6)).le.trans h₁)
    ((one_div_pos.mpr (hx.1 4)).le.trans h₂)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hz')) he) (by norm_num)

end LeanTheory.CRN.Design.Critical.Damping

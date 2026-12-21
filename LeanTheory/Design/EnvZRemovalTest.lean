/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZTurnover

/-! # Bounding the sensor potential from growth and the removal branch alone -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

/-- Growth replacement load per sensor including one sensor equivalent. -/
def loadRate (m E R f : ℝ) := m * (f * R + E) / E

/-- No transfer, ATP, or ADP capture coefficient occurs in this test. -/
def removalTest (k : Fin 11 → ℝ) (m E R f : ℝ) : Prop :=
  let d := loadRate m E R f
  let w := (k 10 + d) / (k 9 + k 10)
  (d + k 8 * (f * R) * w) / k 0 + max 0 (w - 1) ≤ 6 / 5

theorem removal_potential (k : Fin 11 → ℝ) (m E R f : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f)
    (h : removalTest k m E R f) :
    ∃ l : Potential (freeze k x hk hx.1) (k 10), l.a + l.extra ≤ 6 / 5 := by
  let q := freeze k x hk hx.1
  let d := loadRate m E R f
  let H := k 8 * (f * R)
  have hr : 0 < R := by linarith
  have hd : 0 ≤ d := by
    unfold d loadRate
    have : 0 < f := by linarith
    positivity
  have hH : q.H ≤ H := mul_le_mul_of_nonneg_left
    (show x 6 ≤ f * R by linarith [hx.1 7]) (hk 8).le
  have upper (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ d) :
      q.H * ((k 10 + u) / q.K) ≤ H * ((k 10 + d) / q.K) :=
    mul_le_mul hH (div_le_div_of_nonneg_right (add_le_add le_rfl hu') q.hK.le)
      (div_nonneg (add_nonneg (hk 10).le hu) q.hK.le) (q.hH.le.trans hH)
  have hn : Nonempty (Potential q (k 10)) := by
    by_cases ha : competition q ≤ 6 / 5
    · apply equilibrium_potential k m E R x hk hm hx tx
      have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
      linarith [mul_le_mul_of_nonneg_right ha hE.le,mul_le_mul_of_nonneg_right hf₀ hr.le,
        hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
    apply potential_exists
    have hl : (d + H * ((k 10 + d) / q.K)) / q.A ≤ 6 / 5 :=
      (le_add_of_nonneg_right (le_max_left _ _)).trans h
    have hc := (div_le_iff₀ q.hA).mp (hl.trans (le_of_not_ge ha))
    have hu := upper 0 le_rfl hd
    rw [add_zero] at hu
    linarith only [hc,hu,hd]
  obtain ⟨l⟩ := hn
  have hl := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) x
    (fun i => (hx.1 i).le) tx).1
  have hb : l.rate ≤ d := by
    apply (le_div_iff₀ hE).mpr
    rw [potential_rate k m E R x hk hx l tx]
    exact mul_le_mul_of_nonneg_left (by unfold Potential.W; linarith [hx.1 7]) hm
  refine ⟨l,le_trans ?_ h⟩
  refine add_le_add ((le_div_iff₀ q.hA).mpr ?_) (max_le_max le_rfl
    (sub_le_sub (div_le_div_of_nonneg_right (add_le_add le_rfl hb) q.hK.le) le_rfl))
  rw [mul_comm,l.adp]
  exact add_le_add hb (upper _ l.nonneg hb)


/-- A residence-time comparison and an ADP release comparison suffice.
The load bound D can use an upper estimate of the phosphorylated pool. -/
theorem removal_pair (k : Fin 11 → ℝ) (m E R f D : ℝ) (hk : ∀ i, 0 < k i)
    (hf : 0 ≤ f * R) (hd : loadRate m E R f ≤ D)
    (hK : D ≤ k 9 + (k 9 + k 10) / 5)
    (ha : D + 6 / 5 * k 8 * (f * R) ≤ k 0) : removalTest k m E R f := by
  have hw : (k 10 + loadRate m E R f) / (k 9 + k 10) ≤ 6 / 5 :=
    (div_le_iff₀ (add_pos (hk 9) (hk 10))).mpr (by linarith)
  apply le_trans (b := (1 : ℝ) + 1 / 5) _ (by norm_num)
  refine add_le_add ((div_le_iff₀ (hk 0)).mpr ?_) (max_le (by norm_num) (by linarith))
  linarith only [ha,hd,mul_le_mul_of_nonneg_left hw (mul_nonneg (hk 8).le hf)]

/-- At most twelve phosphorylated regulators per sensor, with the same
removal chemistry in the half-life assay and the target system. -/
theorem removal_time (k : Fin 11 → ℝ) (m E R f s T : ℝ) (hk : ∀ i, 0 < k i)
    (hm : 0 ≤ m) (hE : 0 < E) (hf : 0 ≤ f * R) (hp : f * R ≤ 12 * E)
    (hs : 0 < s) (hhalf : Real.log 2 ≤ k 10 * s) (hd : m * T = Real.log 2)
    (ht : 65 * s ≤ T) (ha : 13 * m + 6 / 5 * k 8 * (f * R) ≤ k 0) :
    removalTest k m E R f := by
  apply removal_pair k m E R f (13*m) hk hf _ _ ha
  · apply (div_le_iff₀ hE).mpr
    linarith only [mul_le_mul_of_nonneg_left hp hm]
  · apply le_of_mul_le_mul_right _ hs
    linarith only [mul_le_mul_of_nonneg_left ht hm,hd,hhalf,mul_pos (hk 9) hs]

end LeanTheory.CRN.Design.Sensor

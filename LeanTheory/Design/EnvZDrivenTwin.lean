/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenReleaseFamily

/-! # Two phosphate balances for slow ADP release -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- Productive capture relative to ADP capture including dilution. -/
def loadRatio (k : Fin 11 → ℝ) (m : ℝ) :=
  k 2 * k 4 / (k 1 * (k 3 + k 4 + m))

/-- Compensate the phosphate balance for ADP loading and the depletion
of the removal complex by growth. -/
def high (n γ δ : ℝ) (x : State) :=
  x 3 + x 5 + x 6 + x 7 + γ * x 2 - n * (x 0 + x 7) - δ * x 7

/-- A smaller weight on donor probes the stock of sensor outside ADP. -/
def low (n b d : ℝ) (x : State) :=
  0.091 * (x 3 + x 5 - d * x 5) + b * x 2 - n * (x 0 + x 7)

theorem load_eq (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) :
    let n := loadRatio k m
    0 < n ∧ n * k 1 = k 4 / (k 3 + k 4 + m) * k 2 ∧
    k 4 * y 2 = n * ((k 0 + m) * y 0 + m * y 7) ∧
    Sensor.ratio k * y 0 ≤ n * y 0 + y 2 := by
  intro n
  have hd := add_pos (add_pos (hk 3) (hk 4)) hm
  have hn : 0 < n := div_pos (mul_pos (hk 2) (hk 4)) (mul_pos (hk 1) hd)
  have h₀ := hy.2 0
  have h₂ := hy.2 2
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₂ h₇
  have he : n * k 1 = k 4 / (k 3 + k 4 + m) * k 2 := by
    unfold n loadRatio
    have := hk 1
    field_simp
  have hi : k 1 * y 1 = (k 0 + m) * y 0 + m * y 7 := by linarith only [h₀,h₇]
  have ht : k 4 * y 2 = n * ((k 0 + m) * y 0 + m * y 7) := by
    rw [← hi,← mul_assoc,he]
    apply mul_left_cancel₀ hd.ne'
    rw [← mul_assoc,← mul_assoc,← mul_assoc (k 3 + k 4 + m) (_ / _),mul_div_cancel₀ _ hd.ne']
    linarith only [congrArg (fun t => t * k 4) h₂]
  refine ⟨hn,he,ht,?_⟩
  have hD := add_pos (hk 3) (hk 4)
  have ha : (k 3 + k 4) * Sensor.ratio k = (k 3 + k 4 + m) * n := by
    unfold Sensor.ratio n loadRatio
    have := hk 1
    field_simp
  apply le_of_mul_le_mul_left _ hD
  linarith only [ht,congrArg (fun t => t * y 0) ha,mul_pos (hk 3) (hy.1 2),
    mul_pos (mul_pos hn (hk 0)) (hy.1 0),mul_pos (mul_pos hn hm) (hy.1 7)]

theorem high_speed {n γ δ : ℝ} (hn : n * k 1 = γ * k 2)
    (hg : γ * (k 3 + k 4 + m) = k 4) (hd : δ * (k 9 + k 10 + m) = k 10 - n * m)
    (x : State) :
    high n γ δ (velocity k m E R x) =
      n * (k 0 + m) * x 0 - δ * k 8 * x 0 * x 6 - m * (x 3 + x 5 + x 6 + x 7) := by
  norm_num [high,velocity,envz_field]
  linarith only [congrArg (fun t => t * x 1) hn,congrArg (fun t => t * x 2) hg,
    congrArg (fun t => t * x 7) hd]

/-- At a stationary value of the compensated balance, free output is
bounded using the upper ADP estimate. -/
theorem high_limit (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hr : 35 * E ≤ R)
    (hp : y 6 + y 7 ≤ 0.30 * R) {v : State}
    (hv : ∀ i, 0 ≤ v i) (ha : v 0 ≤ 1.2 * y 0)
    {n γ δ : ℝ} (hn : n * k 1 = γ * k 2)
    (hg : γ * (k 3 + k 4 + m) = k 4) (hd : δ * (k 9 + k 10 + m) = k 10 - n * m)
    (hb : 0 ≤ δ * k 8)
    (hs : high n γ δ (velocity k m E R v) = 0) :
    v 6 ≤ 0.4 * R := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hz := high_speed (E := E) (R := R) hn hg hd y
  rw [show velocity k m E R y = 0 from funext hy.2,show high n γ δ 0 = 0 by simp [high]] at hz
  rw [high_speed hn hg hd] at hs
  by_contra! h
  have hc : y 6 ≤ v 6 := by linarith only [hp,h,hr,hE,hy.1 7]
  have hi : (n * (k 0 + m) - δ * k 8 * v 6) * v 0 ≤
      1.2 * (m * (y 3 + y 5 + y 6 + y 7)) := by
    apply le_of_mul_le_mul_left _ (hy.1 0)
    linarith only [congrArg (fun t => t * v 0) hz,
      mul_le_mul_of_nonneg_left hc (mul_nonneg (mul_nonneg hb (hv 0)) (hy.1 0).le),
      mul_le_mul_of_nonneg_left ha (mul_pos hm
        (add_pos (add_pos (add_pos (hy.1 3) (hy.1 5)) (hy.1 6)) (hy.1 7))).le]
  have hu : y 3 + y 5 ≤ E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 7]
  linarith only [hi,hs,mul_lt_mul_of_pos_left h hm,mul_le_mul_of_nonneg_left hp hm.le,
    mul_le_mul_of_nonneg_left hr hm.le,mul_le_mul_of_nonneg_left hu hm.le,
    mul_nonneg hm.le (hv 3),mul_nonneg hm.le (hv 5),mul_nonneg hm.le (hv 7),mul_pos hm hE]

/-- Comparing the two maxima guarantees ample substrate at a maximum
of the donor-weighted balance. -/
theorem twin_peak (hm : 0 < m) (hE : 0 < E) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ha : ∀ v ∈ S, v 0 ≤ 1.2 * y 0)
    {n γ δ b d : ℝ} (hn : n * k 1 = γ * k 2)
    (hg : γ * (k 3 + k 4 + m) = k 4) (hd : δ * (k 9 + k 10 + m) = k 10 - n * m)
    (hb : 0 ≤ δ * k 8) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hb₀ : 0 ≤ b)
    (hγ : b ≤ γ) (hγ' : γ ≤ 1) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    {x : State} (hx : x ∈ S) :
    ∃ w ∈ S, low n b d x ≤ low n b d w ∧
      low n b d (velocity k m E R w) = 0 ∧ 0.5 * y 4 ≤ w 4 := by
  obtain ⟨z,hz,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩
    (show Continuous (low n b d) by unfold low; fun_prop).continuousOn
  obtain ⟨w,hw,hl,hs⟩ := peak_linear hS hz (low n b d) (by unfold low; fun_prop) (by
    intro p r h
    have h' := hasDerivAt_pi.mp h
    exact (((((h' 3).add (h' 5)).sub ((h' 5).const_mul d)).const_mul 0.091).add
      ((h' 2).const_mul b)).sub (((h' 0).add (h' 7)).const_mul n))
  obtain ⟨v,hv,hv',hs'⟩ := peak_linear hS hw (high n γ δ) (by unfold high; fun_prop) (by
    intro p r h
    have h' := hasDerivAt_pi.mp h
    exact ((((((h' 3).add (h' 5)).add (h' 6)).add (h' 7)).add
      ((h' 2).const_mul γ)).sub (((h' 0).add (h' 7)).const_mul n)).sub ((h' 7).const_mul δ))
  have nv := hS.nonneg v hv
  have nw := hS.nonneg w hw
  have hy' := high_limit hm hE hy hr hp nv (ha v hv) hn hg hd hb hs'
  have he : v 0 + v 1 + v 2 + v 3 + v 5 + v 7 = E := congrFun (hS.totals v hv) 0
  have hu : high n γ δ v ≤ low n b d v + v 6 + E := by
    unfold high low
    linarith only [he,nv 0,nv 1,nv 3,mul_nonneg hδ (nv 7),mul_le_mul_of_nonneg_right hd₁ (nv 5),
      mul_nonneg hb₀ (nv 2),mul_le_mul_of_nonneg_right hγ' (nv 2)]
  have ht : w 4 + w 5 + w 6 + w 7 = R := congrFun (hS.totals w hw) 1
  have he' : w 0 + w 1 + w 2 + w 3 + w 5 + w 7 = E := congrFun (hS.totals w hw) 0
  have ht' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hle : low n b d v ≤ low n b d w := (hmax hv).trans hl
  refine ⟨w,hw,(hmax hx).trans hl,hs,?_⟩
  have hi : low n b d w + w 6 ≤ high n γ δ w := by
    unfold high low
    linarith only [nw 3,nw 5,mul_nonneg hd₀ (nw 5),mul_le_mul_of_nonneg_right hγ (nw 2),
      mul_le_mul_of_nonneg_right hδ' (nw 7)]
  linarith only [hi,hv',hu,hle,hy',ht,ht',he',nw 0,nw 1,nw 2,nw 3,hr,hE,hy.1 5,hy.1 6,hy.1 7]

end LeanTheory.CRN.Design.Critical.Driven

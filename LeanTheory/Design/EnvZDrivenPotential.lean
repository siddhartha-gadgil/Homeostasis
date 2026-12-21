/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenBrakeFamily

/-! # A free regulator floor from the phosphate potential -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

open Copy Copy.Center

/-- At a maximum of the phosphate potential, excess free output
limits the potential relative to ADP-bound sensor. -/
theorem potential_cap (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {v : State} (hv : v ∈ S) (hs : D k (velocity k m E R v) = 0)
    (hp : y 6 ≤ v 6) :
    y 0 * D k v ≤ v 0 * D k y := by
  have hy' := potential_drift hk m E R y
  rw [show velocity k m E R y = 0 from funext hy.2,
    show D k 0 = 0 by simp [D,Cut.total,H,A,Z,T]] at hy'
  have hv' := potential_drift hk m E R v
  rw [hs] at hv'
  have hb : 0 < β k := div_pos (hk 10) (add_pos (hk 9) (hk 10))
  apply le_of_mul_le_mul_left _ hm
  linarith only [congrArg (fun t => v 0 * t) hy',congrArg (fun t => y 0 * t) hv',
    mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_pos (mul_pos (hk 8) hb) (hy.1 0)).le
      (hS.nonneg v hv 0))]

/-- The stock ceiling can be supplied by a kinetic bound or by the
total abundance of sensor. -/
theorem potential_floor (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ha : ∀ v ∈ S, v 0 + v 7 ≤ 1.8 * y 0)
    (hw : ∀ v ∈ S, Sensor.ratio k * (v 0 + v 7) ≤ 0.29 * R)
    {x : State} (hx : x ∈ S) : 0.5 * y 4 ≤ x 4 := by
  obtain ⟨v,hv,hl,hs⟩ := peak_linear hS hx (D k)
    (by unfold D Cut.total H A Z T; fun_prop) (fun _ _ h => (derivatives k h).1)
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hn := hS.nonneg x hx
  have he' : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have ht' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  obtain ⟨hα,hτ,hβ,_⟩ := coeff hk
  have hb : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr
    (le_add_of_nonneg_left (hk 9).le)
  have hτ' : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr
    (le_add_of_nonneg_right (hk 4).le)
  have hu : R - x 4 ≤ D k v + Sensor.ratio k * (x 0 + x 7) + E := by
    unfold D Cut.total H A Z T at hl ⊢
    linarith only [hl,he',ht',hn 0,hn 1,hn 2,hn 3,hn 5,
      mul_le_mul_of_nonneg_right hb (hn 7),mul_le_mul_of_nonneg_right hτ' (hn 2)]
  by_cases hg : D k v ≤ y 6 + y 7 + E
  · linarith only [hg,hu,hw x hx,hr,hp,ht,hy.1 5,hy.1 4,hy.1 6,hy.1 7]
  have hv' := hS.nonneg v hv
  have he'' : v 0 + v 1 + v 2 + v 3 + v 5 + v 7 = E := congrFun (hS.totals v hv) 0
  have hy' : y 6 ≤ v 6 := by
    unfold D Cut.total H A Z T at hg
    linarith only [hg,he'',hy.1 7,hv' 0,hv' 1,mul_nonneg hτ.le (hv' 2),
      mul_nonneg hα.le (add_nonneg (hv' 0) (hv' 7)),mul_nonneg hβ.le (hv' 7)]
  have hc := potential_cap hk hm hy hS hv hs hy'
  have hd : 0 < D k y := by
    by_contra! hn'
    have he₀ : 0 < E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    have hv₀ : 0 < D k v := by linarith only [hg,he₀,hy.1 6,hy.1 7]
    exact (mul_pos (hy.1 0) hv₀).not_ge
      (hc.trans (mul_nonpos_of_nonneg_of_nonpos (hv' 0) hn'))
  have hlim : D k v ≤ 1.8 * D k y := by
    apply le_of_mul_le_mul_left _ (hy.1 0)
    linarith only [hc,mul_le_mul_of_nonneg_right (ha v hv) hd.le,mul_nonneg (hv' 7) hd.le]
  have hpot : D k y + Sensor.ratio k * y 0 ≤ y 6 + y 7 + E := by
    unfold D Cut.total H A Z T
    linarith only [he,hy.1 0,hy.1 1,hy.1 7,mul_pos hτ (hy.1 2),
      mul_pos hα (hy.1 7),mul_pos hβ (hy.1 7)]
  linarith only [hu,hlim,hpot,mul_le_mul_of_nonneg_left (ha x hx) hα.le,
    ht,hr,hp,hy.1 5,hy.1 4,hy.1 6,hy.1 7]

end LeanTheory.CRN.Design.Critical.Driven

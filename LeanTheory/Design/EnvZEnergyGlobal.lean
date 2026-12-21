/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZEnergyStock

/-! # Convergence from cumulative sensor occupancy -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Energy

open Phase Sensor Set Real Damping


variable {k : Fin 11 → ℝ} {m E R θ ρ γ : ℝ} {y : State}

theorem weighted (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (ho : y 6 = θ * Growth.Y k)
    (c : Regime k m θ ρ) (w : Weights k m R)
    (h : 0.9 * ρ * β k * k 8 * E < m / 2 * w.N) : Global k m E R := by
  have hp : 0 < w.N := add_pos zero_lt_one (mul_pos w.hb (add_pos (hk 0) hm))
  let a := 0.9 * ρ * β k * k 8
  have ha : 0 < a := mul_pos (mul_pos (mul_pos (by norm_num) c.scale)
    (coeff hk).2.2.1) (hk 8)
  apply global_of_attractor hk hm hE hr y hy
  apply attract hk hm c hy ho (fun x => a * w.stock x / w.N)
  · unfold Weights.stock
    fun_prop
  · intro g v hg
    have d := hasDerivAt_pi.mp hg
    exact ((((((d 3).add (d 5)).sub ((d 5).const_mul w.d)).div_const w.l).add
      ((d 2).const_mul w.q) |>.sub (((d 0).add (d 7)).const_mul w.b)).const_mul a).div_const w.N
  intro x hx ht
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne']
  unfold a
  linarith only [h,mul_le_mul_of_nonneg_left (w.bound hk hm hx ht)
    (show 0 ≤ 0.9 * ρ * β k * k 8 from ha.le)]

/-- The sensor correction is eliminated using only equilibrium information. -/
theorem averaged (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (hr' : 2 * R ≤ 3 * y 4)
    (hs : 5 * m ≤ k 0 * ratio k) (hK : k 9 + k 10 ≤ 4 * m)
    (hw : 2 * k 8 * y 6 ≤ m)
    (hflux : 2.7 * k 8 * (k 0 * ratio k) * (y 0 + y 7) < m ^ 2) :
    Global k m E R := by
  let θ := y 6 / Growth.Y k
  let ρ := k 8 * Growth.Y k / m
  have hY := Growth.Y_pos hk
  have ho : θ * Growth.Y k = y 6 := div_mul_cancel₀ _ hY.ne'
  have hρ : ρ * m = k 8 * Growth.Y k := div_mul_cancel₀ _ hm.ne'
  have hp : 0 < ρ := div_pos (mul_pos (hk 8) hY) hm
  have he : ρ * β k * m = k 0 * ratio k := by
    linarith only [(identities hk).2.2,congrArg (fun t => t * β k) hρ]
  have c : Regime k m θ ρ := by
    refine ⟨(div_pos (hy.1 6) hY).le,hp,hK,by linarith only [hρ],?_,?_⟩
    · apply le_of_mul_le_mul_right _ hm
      linarith only [hw,congrArg (fun t => θ * t) hρ,congrArg (fun t => k 8 * t) ho]
    apply le_of_mul_le_mul_right _ hm
    linarith only [he,hs]
  obtain ⟨w⟩ := weights hk hm hr
  apply weighted hk hm hE hr hy ho.symm c w
  have hn : 0 < w.N := add_pos zero_lt_one (mul_pos w.hb (add_pos (hk 0) hm))
  apply lt_of_mul_lt_mul_right _ hm.le
  linarith only [mul_lt_mul_of_pos_right hflux hn,
    mul_le_mul_of_nonneg_left (w.capacity hk hm hy hr')
      (mul_pos (hk 8) (mul_pos (hk 0) (coeff hk).1)).le,
    congrArg (fun t => t * k 8 * E) he]

/-- The measured pool bounds the equilibrium flux needed in the energy test. -/
theorem pool_flux (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hl : 7 * E ≤ y 6 + y 7) (hh : 16 * y 7 ≤ y 0)
    (hK : k 9 + k 10 ≤ 3.4 * m) :
    2 * k 8 * y 6 ≤ m ∧ 2.7 * k 8 * (k 0 * ratio k) * (y 0 + y 7) < m ^ 2 := by
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hw : k 8 * y 6 ≤ 0.275 * m := by
    apply le_of_mul_le_mul_right _ (hy.1 0)
    linarith only [h₇,mul_le_mul_of_nonneg_right hK (hy.1 7).le,
      mul_le_mul_of_nonneg_left hh hm.le]
  have hd : D k y ≤ y 6 + y 7 + E := by
    unfold D Cut.total H A Z T
    obtain ⟨ha,hτ,hb,_⟩ := coeff hk
    linarith only [he,hy.1 0,hy.1 1,hy.1 7,mul_pos hτ (hy.1 2),mul_pos hb (hy.1 7),
      mul_pos ha (add_pos (hy.1 0) (hy.1 7))]
  have hβ : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr
    (le_add_of_nonneg_left (hk 9).le)
  have drift := potential_drift hk m E R y
  rw [show velocity k m E R y = 0 from funext hy.2,
    show D k 0 = 0 by simp [D,Cut.total,H,A,Z,T]] at drift
  have hp : y 6 + y 7 + E + 4.4 * y 7 ≤ 1.2 * y 6 := by
    linarith only [he,hh,hl,hE,hy.1 1,hy.1 2,hy.1 3,hy.1 5]
  have hu : k 0 * ratio k * y 0 ≤ 1.2 * m * y 6 := by
    linarith only [drift,mul_le_mul_of_nonneg_left hd hm.le,
      mul_le_mul_of_nonneg_left hp hm.le,mul_le_mul_of_nonneg_left hβ
        (mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 6)).le,h₇,
      mul_le_mul_of_nonneg_right hK (hy.1 7).le]
  refine ⟨by linarith only [hm,hw],?_⟩
  linarith only [mul_le_mul_of_nonneg_left hu (hk 8).le,mul_le_mul_of_nonneg_left hw hm.le,
    mul_le_mul_of_nonneg_left hh (mul_pos (hk 8) (mul_pos (hk 0) (coeff hk).1)).le,
    sq_pos_of_pos hm]

theorem flux (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hR : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y 6 + y 7) (hh : 16 * y 7 ≤ y 0)
    (hK : k 9 + k 10 ≤ 3.4 * m) :
    2 * k 8 * y 6 ≤ m ∧ 2.7 * k 8 * (k 0 * ratio k) * (y 0 + y 7) < m ^ 2 :=
  pool_flux hk hm hE hy (by linarith only [hE,hR,hl]) hh hK

/-- No separate lower or upper bound on either removal exit rate. -/
theorem occupancy_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (hR : 35 * E ≤ R)
    (hl : 0.24 * R ≤ x 6 + x 7) (hu : x 6 + x 7 ≤ 0.30 * R)
    (hh : 16 * x 7 ≤ x 0)
    (hg : γ = 1 / 2 ∨ (x 0 + x 7) / (x 0 + x 7 + x 1) ≤ γ)
    (ha : γ * ratio k * E ≤ R / 35) : Global k m E R := by
  have hr : 0 < R := by linarith only [hE,hR]
  rcases le_total (k 9 + k 10) (3.4 * m) with hs|hs
  · obtain ⟨hw,hflux⟩ := flux hk hm hE hx hR hl hh hs
    have tx := equilibrium_totals hm x hx.2
    have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
    have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
    have hv : 2 * R ≤ 3 * x 4 := by
      linarith only [ht,he,hR,hu,hE,hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
    exact averaged hk hm hE hr hx hv (Pool.supply hk hm hE hx hR hl hg ha)
      (by linarith only [hs,hm]) hw hflux
  apply global_of_class hm
  apply scaled_sparse k m E R ((x 6 + x 7) / R) γ (1 / 17) x hk hm.le hE hx
    (equilibrium_totals hm x hx.2) (W := R / 35) (by linarith) (by linarith)
    (div_mul_cancel₀ _ hr.ne').symm
    ((le_div_iff₀ hr).mpr hl) ((div_le_iff₀ hr).mpr (by linarith))
    hg ?_ (by norm_num) ha ?_
  · rw [div_le_iff₀ (add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1))]
    linarith only [hh,hx.1 1]
  linarith only [mul_le_mul_of_nonneg_left hu hm.le,mul_pos hm (hx.1 7),
    mul_le_mul_of_nonneg_left hR hm.le,mul_le_mul_of_nonneg_right hs hr.le,
    mul_pos (hk 9) hE,mul_pos hm hr]

end LeanTheory.CRN.Design.Critical.Copy.Center.Energy

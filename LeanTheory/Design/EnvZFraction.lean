/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSubcritical

/-! # Relative saturation of the subcritical regulator pool -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical

open Phase Sensor Filter Set
open scoped Topology

variable {k : Fin 11 → ℝ} {E H R m : ℝ}

theorem pool_balance (x : State) (hv : Growth.Steady k m E R x) :
    k 7 * x 5 = k 10 * x 7 + m * (x 6 + x 7) ∧
    (k 9 + k 10 + m) * x 7 = k 8 * x 0 * x 6 ∧
    k 5 * x 3 * x 4 = (k 6 + k 7 + m) * x 5 := by
  have hc := hv 5
  have hy := hv 6
  have hh := hv 7
  norm_num [envz_field] at hc hy hh
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Dilution imposes a nonzero unphosphorylated fraction at every total. -/
theorem fraction_floor (hk : ∀ i, 0 < k i) (hm : 0 < m) (hR : 0 < R)
    (x : State) (hx : Growth.PositiveSteady k m E R x) (ht : envzCons x = ![E, R]) :
    m / (k 7 + m) ≤ (R - (x 6 + x 7)) / R ∧
    (R - (x 6 + x 7)) / R ≤ (R - x 6) / R := by
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun ht 1
  constructor
  · rw [div_le_div_iff₀ (add_pos (hk 7) hm) hR]
    linarith only [(pool_balance x hx.2).1,mul_pos (hk 10) (hx.1 7),
      mul_pos (hk 7) (hx.1 4),congrArg (fun z => k 7 * z) hr]
  exact div_le_div_of_nonneg_right (by linarith [hx.1 7]) hR.le

private theorem ceiling (hk : ∀ i, 0 < k i) (hE : 0 < E) {A : ℝ} (hA : 0 < A)
    (hm : 0 < m) (hm' : m ≤ 1) (hR : 0 < R)
    (x : State) (hx : Growth.PositiveSteady k m E R x) (ht : envzCons x = ![E, R])
    (ha : x 0 ≤ A * m) (hp : E / 2 ≤ x 3) :
    let B := k 8 * A / (k 9 + k 10)
    let C := (k 10 * B + 1) / k 7
    let D := (k 6 + k 7 + 1) * C / (k 5 * (E / 2))
    (R - x 6) / R ≤ (B + C + D) * m := by
  intro B C D
  obtain ⟨h₁,h₂,h₃⟩ := pool_balance x hx.2
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun ht 1
  have hh : x 7 ≤ B * m * R := by
    have hK := add_pos (hk 9) (hk 10)
    unfold B
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hK]
    linarith only [h₂,mul_pos hm (hx.1 7),mul_le_mul_of_nonneg_left
      (mul_le_mul ha (show x 6 ≤ R by linarith [hx.1 4,hx.1 5,hx.1 7]) (hx.1 6).le
        (mul_pos hA hm).le) (hk 8).le]
  have hc : x 5 ≤ C * m * R := by
    unfold C
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (hk 7)]
    linarith only [h₁,mul_le_mul_of_nonneg_left hh (hk 10).le,
      mul_le_mul_of_nonneg_left (show x 6 + x 7 ≤ R by linarith [hx.1 4,hx.1 5]) hm.le]
  have hu : x 4 ≤ D * m * R := by
    unfold D
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (mul_pos (hk 5) (half_pos hE))]
    linarith only [h₃,mul_le_mul_of_nonneg_right hp (mul_pos (hk 5) (hx.1 4)).le,
      mul_le_mul_of_nonneg_right hm' (hx.1 5).le,mul_le_mul_of_nonneg_left hc
        (add_pos (add_pos (hk 6) (hk 7)) zero_lt_one).le]
  rw [div_le_iff₀ hR]
  linarith only [hh,hc,hu,hr]


/-- Both steady-state fractional deficits are of order m uniformly over
all positive totals up to H strictly below the undiluted set point. -/
theorem fractional_saturation (hk : ∀ i, 0 < k i) (hE : 0 < E) (hH : 0 < H)
    (hs : H < Growth.Y k) :
    ∃ C : ℝ, 0 < C ∧ ∀ m R : ℝ, 0 < m → 0 < R → R ≤ H →
      ∀ x : State, Growth.PositiveSteady k m E R x → envzCons x = ![E, R] →
        m / (k 7 + m) ≤ (R - (x 6 + x 7)) / R ∧
        (R - (x 6 + x 7)) / R ≤ (R - x 6) / R ∧ (R - x 6) / R ≤ C * m := by
  obtain ⟨p⟩ := gauge hk hE hH hs
  have hp := p.pos
  have hτ := (coeff hk).2.1
  let A := 2 * (E + H) / p.rate
  have hA : 0 < A := by unfold A; positivity
  let B := k 8 * A / (k 9 + k 10)
  let C := (k 10 * B + 1) / k 7
  let D := (k 6 + k 7 + 1) * C / (k 5 * (E / 2))
  let G := (1 + 1 / τ k) * A / (E / 2)
  let M := max (B + C + D) (max G 1)
  have hM : 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M,zero_lt_one.trans_le hM,?_⟩
  intro m R hm hR hr x hx ht
  obtain ⟨h₁,h₂⟩ := fraction_floor hk hm hR x hx ht
  refine ⟨h₁,h₂,?_⟩
  by_cases h : 1 ≤ M * m
  · exact le_trans ((div_le_iff₀ hR).mpr (by linarith [hx.1 6])) h
  have hm' : m ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hM hm.le]
  have hn (i) := (hx.1 i).le
  have hS : Core k m E R {x} := by
    refine ⟨isCompact_singleton,by simpa,by simpa,?_⟩
    intro z hz
    rw [show z = x from hz]
    refine ⟨fun _ => x,rfl,fun _ => rfl,?_⟩
    intro t
    rw [show velocity k m E R x = 0 from funext hx.2]
    exact hasDerivAt_const _ _
  have hw : W k x ≤ A * m := by
    unfold A
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [p.trap hm.le hr hS x rfl]
  have ha : x 0 ≤ A * m := by
    linarith only [hw,(lower hk x hn).2,hn 1,hn 4,hn 5,hn 7,mul_nonneg hτ.le (hn 2)]
  have h₃ : E / 2 ≤ x 3 := by
    have hg : G ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hu : G * m ≤ 1 := (mul_le_mul_of_nonneg_right hg hm.le).trans (not_le.mp h).le
    unfold G at hu
    rw [div_mul_eq_mul_div,div_le_iff₀ (half_pos hE)] at hu
    have hd := corner_distance hk x hn ht
    rw [dist_eq_norm] at hd
    have hl := (norm_le_pi_norm (x - corner E R) 3).trans hd
    change ‖x 3 - E‖ ≤ _ at hl
    rw [Real.norm_eq_abs] at hl
    linarith only [hu,(abs_le.mp hl).1,
      mul_le_mul_of_nonneg_left hw (show 0 ≤ 1 + 1 / τ k by positivity)]
  exact (ceiling hk hE hA hm hm' hR x hx ht ha h₃).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hm.le)

end LeanTheory.CRN.Design.Critical

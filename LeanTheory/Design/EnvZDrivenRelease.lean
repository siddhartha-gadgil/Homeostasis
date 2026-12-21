/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenFastFloor

/-! # Global convergence with no ceiling on ADP occupancy -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- Only the equilibrium product of competition and free ADP stock
needs testing. Modest catalytic loss does not require even that test. -/
theorem release_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hh : 60 * (y 7 + 2 * (y 3 + y 5)) ≤ y 1 + y 2)
    (hx : 8 * R * (y 7 + 2 * (y 3 + y 5)) ≤ y 0 * (y 6 + y 7))
    (hc : 0.25 * m * R ≤ k 10 * y 7 → Sensor.ratio k * y 0 ≤ 0.24 * R) :
    Global k m E R := by
  have hR : 0 < R := by linarith only [hr,hE]
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hd : 8 * R * y 7 ≤ y 0 * (y 6 + y 7) := by
    linarith only [hx,mul_pos hR (add_pos (hy.1 3) (hy.1 5))]
  have hu : y 3 + y 5 ≤ 0.04 * y 0 := by
    apply le_of_mul_le_mul_left _ hR
    linarith only [hx,mul_le_mul_of_nonneg_left hp (hy.1 0).le,
      mul_pos hR (hy.1 7),mul_pos hR (hy.1 0)]
  have hl : y 7 ≤ 0.04 * y 0 := by
    apply le_of_mul_le_mul_left _ hR
    linarith only [hd,mul_le_mul_of_nonneg_left hp (hy.1 0).le,mul_pos hR (hy.1 0)]
  have hi : 7 * R * y 7 ≤ y 0 * y 6 := by
    have ha : y 0 ≤ R := by linarith only [he,hr,hE,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    linarith only [hd,mul_le_mul_of_nonneg_right ha (hy.1 7).le]
  apply relative_of_floor hk hm hE hy hr hp hh hx
  intro S hS x hz
  rcases le_total (k 10 * y 7) (0.25 * m * R) with ho|ho
  · exact modest_floor hk hm hE hy hS hr hp
      (by linarith only [hh,hy.1 0,hy.1 3,hy.1 5,hy.1 7]) ho hz
  rcases le_total (k 0) (k 3 + k 4) with ha|ha
  · have hs (v) (hv : v ∈ S) : v 0 + v 7 ≤ 1.2 * y 0 :=
      (ceiling_cases hk hm hy hS hi hl hu hv).1 ha
    have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
      (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
    apply potential_floor hk hm hy hS hr hp _ _ hz
    · intro v hv
      linarith only [hs v hv,hy.1 0]
    intro v hv
    linarith only [hc ho,hR,mul_le_mul_of_nonneg_left (hs v hv) hα.le]
  have hs {T : Set State} (hT : Core k m E R T) (v) (hv : v ∈ T) :
      Sensor.ratio k * (v 0 + v 7) ≤ 1.2 * E :=
    (ceiling_cases hk hm hy hT hi hl hu hv).2 ha
  rcases le_total (1.2 * E) (y 6) with hy'|hy'
  · exact wide_floor hk hm hE hy hS hr hp ho hs hy' hz
  exact narrow_floor hk hm hE hy hS hr ho hy' hz (hs hS x hz)

/-- A rate or a flux comparison suffices, without any bound on
the rates of nucleotide capture. -/
theorem release_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hh : 60 * (y 7 + 2 * (y 3 + y 5)) ≤ y 1 + y 2)
    (hx : 8 * R * (y 7 + 2 * (y 3 + y 5)) ≤ y 0 * (y 6 + y 7))
    (hc : k 4 ≤ 8 * k 0 ∨ 6 * k 10 * y 7 ≤ k 0 * R) :
    Global k m E R := by
  apply release_global hk hm hE hy hr hp hh hx
  intro ho
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have h₀ := hy.2 0
  have h₂ := hy.2 2
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₂ h₇
  have hi : k 1 * y 1 = (k 0 + m) * y 0 + m * y 7 := by linarith only [h₀,h₇]
  have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have hb : (k 0 + m) * (Sensor.ratio k * y 0) ≤ productive k * y 1 := by
    linarith only [congrArg (fun t => Sensor.ratio k * t) hi,
      congrArg (fun t => t * y 1) (supply hk),mul_pos (mul_pos hm (hy.1 7)) hα]
  apply le_of_mul_le_mul_left _ (add_pos (hk 0) hm)
  rcases hc with hf|hf
  · have hq : productive k * y 1 ≤ (k 4 + m) * y 2 := by
      unfold productive
      rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos (hk 3) (hk 4))]
      linarith only [congrArg (fun z => k 4 * z) h₂,mul_pos (mul_pos hm (hy.1 2)) (hk 3)]
    have ht : y 2 ≤ E := by linarith only [he,hy.1 0,hy.1 1,hy.1 3,hy.1 5,hy.1 7]
    linarith only [hb,hq,mul_le_mul_of_nonneg_right hf (hy.1 2).le,
      mul_le_mul_of_nonneg_left ht (add_pos (mul_pos (by norm_num : (0:ℝ) < 8) (hk 0)) hm).le,
      mul_le_mul_of_nonneg_left hr (add_pos (hk 0) hm).le,mul_pos (hk 0) hE,mul_pos hm hE]
  linarith only [hb,free_supply hk hm hy,ho,hf,mul_le_mul_of_nonneg_left hp hm.le,
    mul_le_mul_of_nonneg_left hr hm.le,mul_pos hm hE]

/-- The low-occupancy assumptions convert the removal flux bound
to a comparison of two unimolecular rates. -/
theorem release_rates (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hh : 60 * (y 7 + 2 * (y 3 + y 5)) ≤ y 1 + y 2)
    (hx : 8 * R * (y 7 + 2 * (y 3 + y 5)) ≤ y 0 * (y 6 + y 7))
    (hc : k 4 ≤ 8 * k 0 ∨ k 10 ≤ 350 * k 0) :
    Global k m E R := by
  apply release_test hk hm hE hy hr hp hh hx
  refine hc.imp_right fun ho => ?_
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hb : 2100 * y 7 ≤ R := by
    linarith only [he,hh,hr,hy.1 0,hy.1 3,hy.1 5,hy.1 7]
  linarith only [mul_le_mul_of_nonneg_left hb (hk 0).le,
    mul_le_mul_of_nonneg_right ho (hy.1 7).le]

end LeanTheory.CRN.Design.Critical.Driven

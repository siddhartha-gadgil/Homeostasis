/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCatalytic

/-! # Global stability with unrestricted ATP dissociation -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}

/-- Either productive exit or the effective ATP cycle rate can control the stock. -/
theorem cycle_release (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hh : y 7 ≤ 0.04 * y 0)
    (hf : k 4 ≤ k 0 ∨ 1.25 * cycleRate k m ≤ k 0) :
    Global k m E R := by
  rcases le_total (k 10) (15 * m) with ho|ho
  · exact Copy.Center.Facet.catalytic hk hm hE hy hr (by linarith only [hr,hp]) hp'
      (by linarith only [hh,hy.1 0]) (Or.inr ho)
  rcases le_total (Sensor.ratio k) 2 with hα|hα
  · exact Copy.Center.Facet.catalytic hk hm hE hy hr (by linarith only [hr,hp]) hp'
      (by linarith only [hh,hy.1 0]) (Or.inl hα)
  rcases le_total (k 3 + k 4) (k 0) with ha|ha
  · exact coupled_global hk hm hE hy hr hp hp' hh ha
  obtain ⟨γ,θ,j,l,w,β,s,δ,q⟩ := balanced_exists hk hm hy
  have hR : 0 < R := by linarith only [hr,hE]
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ v hv
  obtain ⟨M,h⟩ := peaks_exist hS ⟨v,hv⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨v,hv⟩ y
  let D := max (U 0) (E * (U 4 + U 5) / y 4)
  have hX : U 0 ≤ D := le_max_left _ _
  have hW : E * (U 4 + U 5) / y 4 ≤ D := le_max_right _ _
  have h₃ (x) (hx : x ∈ S) : x 3 ≤ E := by
    have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
    have h₀ := hS.nonneg x hx
    linarith only [he,h₀ 0,h₀ 1,h₀ 2,h₀ 5,h₀ 7]
  have hv₀ (x) (hx : x ∈ S) : |x 4 - y 4| ≤ U 4 + U 5 := by
    have ht' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    have he : x 4 - y 4 = -(obs y 4 x + obs y 5 x) := by
      norm_num [obs,Filters.read]
      linarith only [ht,ht']
    rw [he,abs_neg]
    exact (abs_add_le _ _).trans (add_le_add ((hu 4).bound x hx) ((hu 5).bound x hx))
  obtain ⟨hY,hC,_,hY'⟩ := parallel_rates hk hm hy hS hu h₃ hv₀ hX hW
  have hD : D ≤ 0 := by
    by_contra! hD
    have hV : E * U 4 ≤ y 4 * D := by
      linarith only [(div_le_iff₀ (hy.1 4)).mp hW,mul_nonneg hE.le (hu 5).pos]
    obtain ⟨hx,hT,hH,hN,hZ⟩ := q.branch_control hk hm hy hS hu hr hp hh ha hf hα hD hX hV hY hY'
    have hw : E * (U 4 + U 5) / y 4 < D := by
      rw [div_lt_iff₀ (hy.1 4)]
      have hc := q.stock_contrast hk hm hy hS hu ha hZ (by linarith only [hD])
      have hv' := q.general_peak hk hm hy hS hu (J := 7.1 * D) (by linarith only [hD])
        hc hY hC (by linarith only [hH,hD]) (by linarith only [hT,hD])
        (by linarith only [hN,hT,hD])
      have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
        congrFun (equilibrium_totals hm y hy.2) 0
      have hi : 22.2 * E + 0.38 * δ * E < y 4 := by
        linarith only [q.weight_cap hk hm hE hy hr hp' ho,ht,hp',hr,hE,he,
          hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
      linarith only [mul_lt_mul_of_pos_right hi hD,
        mul_le_mul_of_nonneg_left hH (mul_nonneg hE.le q.hd),
        mul_le_mul_of_nonneg_left hv' hE.le,mul_le_mul_of_nonneg_left hC hE.le]
    exact (lt_irrefl D) (max_lt hx hw)
  have hzero : U 6 = 0 := by
    obtain ⟨x,hx,u,hb,hi,he⟩ := oriented hm hy hS hu 6
    norm_num [rhs,hi] at he
    have h₄ : U 4 ≤ 0 := by
      apply le_of_mul_le_mul_left _ hE
      linarith only [(div_le_iff₀ (hy.1 4)).mp (hW.trans hD),mul_nonneg hE.le (hu 5).pos]
    apply le_antisymm _ (hu 6).pos
    apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
    have ha' : u 0 - U 6 ≤ 0 := by linarith only [(hb 0).2,hX,hD,(hu 6).pos]
    linarith only [he,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 8).le (hS.nonneg x hx 6)) ha',
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (hk 8) (hy.1 0)).le ((hb 4).2.trans h₄),
      mul_nonneg (mul_pos (hk 8) (hy.1 0)).le (hu 6).pos]
  have hz : M 5 = 0 := by
    obtain ⟨x,hx,he⟩ := (h 5).attained
    exact le_antisymm (he.ge.trans (((hu 6).bound x hx).trans_eq hzero)) (h 5).pos
  obtain ⟨h₀,hz',ht',hv',hd⟩ := comparison hk hm hy hS h (recycle_bounds hk hm hy)
  rw [hz,mul_zero] at h₀ hz' ht' hv' hd
  apply recover hk hm hy hS hv
  intro i
  apply abs_nonpos_iff.mp
  apply ((h i).bound v hv).trans
  fin_cases i <;> norm_num <;> first | assumption | exact hz.le

/-- ADP release need only keep pace with catalysis. -/
theorem catalytic_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hh : y 7 ≤ 0.04 * y 0)
    (hf : k 4 ≤ k 0) :
    Global k m E R := by
  exact cycle_release hk hm hE hy hr hp hp' hh (Or.inl hf)

/-- Replace the removal occupancy by a kinetic comparison at the
largest permitted total phosphorylated output. -/
theorem cycle_release_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hc : k 8 * (0.30 * R) ≤ 0.04 * (k 9 + k 10 + m))
    (ha : k 4 ≤ k 0 ∨ 1.25 * cycleRate k m ≤ k 0) :
    Global k m E R := by
  apply cycle_release hk hm hE hy hr hp hp' _ ha
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
  linarith only [h₇,mul_le_mul_of_nonneg_right hc (hy.1 0).le,
    mul_le_mul_of_nonneg_left hp' (mul_pos (hk 8) (hy.1 0)).le,
    mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 7)]

/-- Replace the removal occupancy by a kinetic comparison at the
largest permitted total phosphorylated output. -/
theorem catalytic_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hc : k 8 * (0.30 * R) ≤ 0.04 * (k 9 + k 10 + m))
    (ha : k 4 ≤ k 0) :
    Global k m E R := by
  apply catalytic_global hk hm hE hy hr hp hp' _ ha
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
  linarith only [h₇,mul_le_mul_of_nonneg_right hc (hy.1 0).le,
    mul_le_mul_of_nonneg_left hp' (mul_pos (hk 8) (hy.1 0)).le,
    mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 7)]

/-- ATP dissociation is arbitrary at fixed equilibrium. Only ATP
capture varies with it. The previous ordering fails throughout. -/
theorem catalytic_family {d : ℝ} (hd : 0 < d) :
    let x : State := ![0.05,0.1,0.2,0.2485,25.15,0.4,9.4485,0.0015]
    let k : Fin 11 → ℝ := ![155,78.015,2*(d+156),d,155,31.1515/(0.2485*25.15),1,30.3515/0.4,
      20.9045/(0.05*9.4485),1,20.9015/0.0015]
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      k 0 = k 4 ∧ k 0 < k 3 + k 4 ∧ 3 < loadRatio k 1 ∧ loadRatio k 1 < 4 ∧
      0.64 < x 3 + x 5 ∧ x 6 + x 7 = 0.27 * 35 ∧ 20 < k 10 * x 7 := by
  intro x k
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> norm_num [x]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [x,k] <;> ring
  have hg : Global k 1 1 35 := by
    apply catalytic_test hk zero_lt_one zero_lt_one hx
    all_goals norm_num [x,k]
  have hb := mul_pos (hk 1) (add_pos (add_pos (hk 3) (hk 4)) zero_lt_one)
  refine ⟨hk,hx,hg,rfl,?_,?_,?_,?_⟩
  · norm_num [k,hd]
  · unfold loadRatio
    rw [lt_div_iff₀ hb]
    dsimp [k]
    linarith only [hd]
  · unfold loadRatio
    rw [div_lt_iff₀ hb]
    dsimp [k]
    linarith only [hd]
  norm_num [x,k]

end LeanTheory.CRN.Design.Critical.Driven

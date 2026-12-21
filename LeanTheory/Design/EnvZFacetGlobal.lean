/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFacetSupport

/-! # An occupancy average for piecewise linear control -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Facet

open Phase Sensor Set Real Energy


variable {k : Fin 11 → ℝ} {m E R θ ρ : ℝ} {y : State}

theorem attract (hk : ∀ i, 0 < k i) (hm : 0 < m) (c : Regime k E θ ρ y)
    (hy : Growth.PositiveSteady k m E R y)
    (L : State → ℝ) (hc : Continuous L)
    (hd : ∀ (g : ℝ → State) (v : State), HasDerivAt g v 0 →
      HasDerivAt (fun t => L (g t)) (L v) 0)
    (hl : ∀ x : State, 0 ≤ x → envzCons x = ![E, R] →
      cost k ρ * x 0 < m + L (velocity k m E R x)) :
    Attractor k m E R y := by
  intro S hS _ z hz
  let f (u : State) (i : Row) := exp (-L u) * size k θ ρ (u - y) i
  have aux (i : Row) := hS.compact.exists_isMaxOn ⟨z,hz⟩ (f := fun u => f u i)
    (show Continuous (fun u => f u i) by
      fin_cases i <;> norm_num [f,size,row,D,lift,H,A,Z,T,Cut.total] <;> fun_prop).continuousOn
  choose w hw hmax using aux
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => f (w j) j)
  let x := w i
  have hx : x ∈ S := hw i
  have top (u : State) (hu : u ∈ S) (j : Row) : f u j ≤ f x i :=
    (hmax j hu).trans (hi j)
  rcases le_or_gt (size k θ ρ (x - y) i) 0 with hn|hn
  · apply sub_eq_zero.mp
    apply injective hk c.below _ (by rw [map_sub,hS.totals z hz,equilibrium_totals hm y hy.2,
      sub_self])
    intro j
    exact abs_nonpos_iff.mp ((lower c _ j).trans (nonpos_of_mul_nonpos_right
      ((top z hz j).trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hn)) (exp_pos _)))
  obtain ⟨J,hJ,he,hder,hb⟩ := touch hm hk c hy (hS.nonneg x hx) (hS.totals x hx) i
    (fun j => le_of_mul_le_mul_left (top x hx j) (exp_pos _))
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift x hx
  have hloc : IsLocalMax (fun t => exp (-L (g t)) * J (g t - y)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    dsimp only
    rw [hg,he]
    exact (mul_le_mul_of_nonneg_left (hJ _) (exp_pos _).le).trans (top _ (hcl t) i)
  have h₁ := hloc.hasDerivAt_eq_zero
    (((hd g _ (dg 0)).neg.exp).mul (hder _ _ ((dg 0).sub_const y)))
  simp only [Pi.neg_apply,hg,he] at h₁
  have h₂ : J (velocity k m E R x) =
      L (velocity k m E R x) * size k θ ρ (x - y) i := by
    apply mul_left_cancel₀ (exp_pos (-L x)).ne'
    linarith only [h₁]
  exfalso
  linarith only [hb,h₂,mul_lt_mul_of_pos_right (hl x (hS.nonneg x hx) (hS.totals x hx)) hn]

theorem weighted (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (c : Regime k E θ ρ y) (w : Energy.Weights k m R)
    (h : cost k ρ * E < m * w.N) : Global k m E R := by
  have hp : 0 < w.N := add_pos zero_lt_one (mul_pos w.hb (add_pos (hk 0) hm))
  have ha : 0 < cost k ρ := mul_pos (mul_pos (mul_pos (by norm_num)
    (add_pos zero_lt_one c.pos)) (hk 8)) (coeff hk).2.2.1
  apply global_of_attractor hk hm hE hr y hy
  apply attract hk hm c hy (fun x => cost k ρ * w.stock x / w.N)
  · unfold Energy.Weights.stock
    fun_prop
  · intro g v hg
    have d := hasDerivAt_pi.mp hg
    exact ((((((d 3).add (d 5)).sub ((d 5).const_mul w.d)).div_const w.l).add
      ((d 2).const_mul w.q) |>.sub (((d 0).add (d 7)).const_mul w.b)).const_mul _).div_const w.N
  intro x hx ht
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [h,mul_le_mul_of_nonneg_left (w.bound hk hm hx ht) ha.le]

/-- This test distinguishes catalytic removal and total chemical exit.
The transfer rate constants are unrestricted. -/
theorem averaged (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (hr' : 2 * R ≤ 3 * y 4)
    (c : Regime k E θ ρ y)
    (h : 3 * k 8 * (k 10 + k 0 * ratio k) * (y 0 + y 7) < m * (k 9 + k 10)) :
    Global k m E R := by
  obtain ⟨w⟩ := Energy.weights hk hm hr
  have hn : 0 < w.N := add_pos zero_lt_one (mul_pos w.hb (add_pos (hk 0) hm))
  have hK := add_pos (hk 9) (hk 10)
  have he : cost k ρ * (k 9 + k 10) = 2 * k 8 * (k 10 + k 0 * ratio k) := by
    have hb : (k 9 + k 10) * β k = k 10 := mul_div_cancel₀ _ hK.ne'
    unfold cost
    linarith only [congrArg (fun t => 2 * k 8 * t) hb,
      congrArg (fun t => 2 * k 8 * β k * t) c.matchRate,
      congrArg (fun t => 2 * k 8 * t) (identities hk).2.2]
  apply weighted hk hm hE hr hy c w
  apply lt_of_mul_lt_mul_right _ hK.le
  linarith only [mul_lt_mul_of_pos_right h hn,congrArg (fun t => E * t) he,
    mul_le_mul_of_nonneg_left (w.capacity hk hm hy hr')
      (mul_pos (hk 8) (add_pos (hk 10) (mul_pos (hk 0) (coeff hk).1))).le]

end LeanTheory.CRN.Design.Critical.Copy.Center.Facet

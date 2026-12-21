/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZEnergyCost

/-! # A weighted quadratic criterion for convergence on compact cores -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Energy

open Phase Sensor Set Real


variable {k : Fin 11 → ℝ} {m E R θ ρ : ℝ} {y x : State}

def joint (ρ : ℝ) (X : Rows) (i : Row) := X i ^ 2 + (ρ * X 4) ^ 2

def paired (ρ : ℝ) (X Y : Rows) (i : Row) := X i * Y i + ρ ^ 2 * X 4 * Y 4

theorem dissipate (hk : ∀ i, 0 < k i) (c : Regime k m θ ρ)
    (hy : Growth.PositiveSteady k m E R y) (ho : y 6 = θ * Growth.Y k)
    (hx : 0 ≤ x) (ht : envzCons (x - y) = 0)
    (i : Row) (h : ∀ j, |row k θ (x - y) j| ≤ |row k θ (x - y) i|) :
    paired ρ (row k θ (x - y)) (row k θ (velocity k m E R x)) i ≤
      (0.9 * ρ * β k * (k 8 * x 0) - m / 2) * joint ρ (row k θ (x - y)) i := by
  let X := row k θ (x - y)
  let w := β k * (x - y) 6
  have hn := mul_nonneg (hk 8).le (hx 0)
  have hb := cost hk c (mul_nonneg (hk 5).le (hx 4)) (mul_pos (hk 5) (hy.1 3)).le X i h
  have hi := input hk c (x - y) i h
  have hu (j : Row) : -(X j * w) ≤ |X j| * |w| := by rw [← abs_mul]; exact neg_le_abs _
  have hv : -(X i * w) - ρ ^ 2 * X 4 * w ≤ 0.9 * ρ * β k * joint ρ X i := by
    apply le_trans _ hi
    change _ ≤ (|X i| + ρ ^ 2 * |X 4|) * |w|
    linarith only [hu i,mul_le_mul_of_nonneg_left (hu 4) (sq_nonneg ρ)]
  have he (j : Row) := evolution (m := m) (E := E) (R := R) hk x y ht ho j
  simp only [show velocity k m E R y = 0 from funext hy.2,sub_zero] at he
  unfold paired
  rw [he i,he 4]
  unfold X w joint at *
  linarith only [hb,mul_le_mul_of_nonneg_left hv hn]

theorem attract (hk : ∀ i, 0 < k i) (hm : 0 < m) (c : Regime k m θ ρ)
    (hy : Growth.PositiveSteady k m E R y) (ho : y 6 = θ * Growth.Y k)
    (L : State → ℝ) (hc : Continuous L)
    (hd : ∀ (g : ℝ → State) (v : State), HasDerivAt g v 0 →
      HasDerivAt (fun t => L (g t)) (L v) 0)
    (hl : ∀ x : State, 0 ≤ x → envzCons x = ![E,R] →
      0.9 * ρ * β k * (k 8 * x 0) < m / 2 + L (velocity k m E R x)) :
    Attractor k m E R y := by
  intro S hS _ z hz
  let f (u : State) (i : Row) := exp (-2 * L u) * joint ρ (row k θ (u - y)) i
  have aux (i : Row) := hS.compact.exists_isMaxOn ⟨z,hz⟩ (f := fun u => f u i)
    (show Continuous (fun u => f u i) by
      fin_cases i <;> norm_num [f,joint,row,D,lift,H,A,Z,T,Cut.total] <;> fun_prop).continuousOn
  choose w hw hmax using aux
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => f (w j) j)
  let x := w i
  have hx : x ∈ S := hw i
  have top (u : State) (hu : u ∈ S) (j : Row) : f u j ≤ f x i :=
    (hmax j hu).trans (hi j)
  have eq (u : State) (hu : u ∈ S) : envzCons (u - y) = 0 := by
    rw [map_sub,hS.totals u hu,equilibrium_totals hm y hy.2,sub_self]
  rcases le_or_gt (joint ρ (row k θ (x - y)) i) 0 with hn|hn
  · apply sub_eq_zero.mp
    apply injective hk (c.below hk) _ (eq z hz)
    intro j
    have hz' := nonpos_of_mul_nonpos_right
      ((top z hz j).trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hn)) (exp_pos _)
    unfold joint at hz'
    have hs := sq_nonneg (ρ * row k θ (z - y) 4)
    exact sq_eq_zero_iff.mp (by linarith only [hz',hs,sq_nonneg (row k θ (z - y) j)])
  have hr (j : Row) : |row k θ (x - y) j| ≤ |row k θ (x - y) i| := by
    exact sq_le_sq.mp (le_of_add_le_add_right (le_of_mul_le_mul_left
      (top x hx j) (exp_pos _)))
  have h₁ := dissipate hk c hy ho (hS.nonneg x hx) (eq x hx) i hr
  have h₂ := hl x (hS.nonneg x hx) (hS.totals x hx)
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift x hx
  have hloc : IsLocalMax (fun t => f (g t) i) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    dsimp only
    rw [hg]
    exact top _ (hcl t) i
  have hL := ((hd g _ (dg 0)).const_mul (-2)).exp
  have hrow (j : Row) := deriv k θ j ((dg 0).sub_const y)
  have hJ := ((hrow i).pow 2).add (((hrow 4).const_mul ρ).pow 2)
  have h₃ := hloc.hasDerivAt_eq_zero (hL.mul hJ)
  norm_num [hg,joint] at h₃
  have h₄ : paired ρ (row k θ (x - y)) (row k θ (velocity k m E R x)) i =
      L (velocity k m E R x) * joint ρ (row k θ (x - y)) i := by
    apply mul_left_cancel₀ (exp_pos (-(2 * L x))).ne'
    unfold paired joint
    linarith only [h₃]
  exfalso
  linarith only [h₁,h₄,mul_lt_mul_of_pos_right h₂ hn]

end LeanTheory.CRN.Design.Critical.Copy.Center.Energy

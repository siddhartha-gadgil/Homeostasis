/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenMixedBox

/-! # Control of ADP stock by the mixed sensor balance -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}

/-- A linear observable can be tested at an absolute deviation maximum. -/
theorem test_linear (hS : Core k m E R S) {x : State} (hx : x ∈ S) (y : State)
    (L : State → ℝ) (hc : Continuous L)
    (hd : ∀ g : ℝ → State, ∀ v, HasDerivAt g v 0 →
      HasDerivAt (fun t => L (g t)) (L v) 0) :
    ∃ z ∈ S, |L x - L y| ≤ |L z - L y| ∧ L (velocity k m E R z) = 0 := by
  obtain ⟨z,hz,he⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩
    (show Continuous (fun v => |L v - L y|) from (hc.sub continuous_const).abs).continuousOn
  obtain ⟨g,hg,hc',hd'⟩ := hS.lift z hz
  have dh := hd' 0
  rw [hg] at dh
  exact ⟨z,hz,he hx,stationary (u := fun v => L v - L y)
    (du := fun v => L (velocity k m E R v)) hz (fun _ hw => he hw) g hg hc'
      ((hd g _ dh).sub_const (L y))⟩

theorem Mix.correction (q : Mix k m y n γ θ j l w β)
    (h : ∀ i, Peak S (obs y i) (M i)) {x : State} (hx : x ∈ S) :
    |mixed n γ θ j l x - mixed n γ θ j l y + n * obs y 0 x| ≤ M 3 + M 5 + M 2 ∧
    |residual θ j l β x - residual θ j l β y - obs y 4 x| ≤ M 3 + M 5 + M 2 + M 6 := by
  have aux {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (i : Filters.Index) :
      -M i ≤ a * obs y i x ∧ a * obs y i x ≤ M i := by
    rw [← abs_le,abs_mul,abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans ((h i).bound x hx)
  have h₁ := aux q.ht q.t1 3
  have h₂ := aux (sub_nonneg.mpr q.t1) (by linarith only [q.ht]) 3
  have h₃ := aux (mul_nonneg q.ht q.hj)
    ((mul_le_of_le_one_right q.ht q.j1).trans q.t1) 5
  have h₄ := aux (sub_nonneg.mpr q.lg) (by linarith only [q.g1,q.hl]) 2
  have h₅ := aux q.hl (q.lg.trans q.g1) 2
  have h₆ := aux q.hb.le q.b1 6
  norm_num [obs,Filters.read,mixed,residual] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2,h₆.1,h₆.2]

theorem Mix.stock_error
    (q : Mix k m y n γ θ j l w β)
    (e : Errors y M B) (b : Band y R) (hB : 0 < B)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hp : ∀ x ∈ S, x 3 ≤ 1.5 * outside y)
    (hn : 500 ≤ n) : M 0 < 0.8 * outside y * B := by
  obtain ⟨x,hx,hx'⟩ := (h 0).attained
  obtain ⟨u,hu,hu',hs⟩ := test_linear hS hx y (mixed n γ θ j l)
      (by unfold mixed; fun_prop) (by
    intro g v h
    have h' := hasDerivAt_pi.mp h
    exact (((((h' 3).add (h' 5)).sub ((h' 5).const_mul j)).const_mul θ).add
      ((h' 2).const_mul (γ-l))).sub (((h' 0).add (h' 7)).const_mul n))
  have he := q.stock (E := E) (R := R) y
  rw [show velocity k m E R y = 0 from funext hy.2,show mixed n γ θ j l 0 = 0 by
    simp [mixed]] at he
  rw [q.stock] at hs
  have h₀ : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have h₁ : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals u hu) 0
  have hid : (w + n * (k 0 + m)) * obs y 0 u =
      n * k 0 * obs y 6 u + θ * j * k 5 * u 3 * (u 4 - y 4) := by
    norm_num [obs,Filters.read]
    linarith only [hs,he,congrArg (fun t => w * t) h₀,congrArg (fun t => w * t) h₁]
  have hn₀ : 0 < n := by linarith only [hn]
  have na := mul_pos hn₀ (hk 0)
  have hw := mul_pos hn₀ (add_pos (hk 0) hm)
  have hb : n * k 0 * y 0 ≤ w * outside y := by
    unfold outside
    linarith only [he,mul_pos (mul_pos hn₀ hm) (add_pos (hy.1 0) (hy.1 7))]
  have hq : θ * j * k 5 * y 4 ≤ w := by linarith only [q.wu,mul_nonneg q.ht hm.le]
  have hr := e.regulator b hB hm hy hS h hu
  have hθ := mul_nonneg (mul_nonneg q.ht q.hj) (hk 5).le
  have h₃ := mul_le_mul (hp u hu) hr (abs_nonneg _) ((hS.nonneg u hu 3).trans (hp u hu))
  have h₂ : |obs y 0 u| ≤ 0.68 * outside y * B := by
    have hi := (congrArg abs hid).le.trans (abs_add_le _ _)
    rw [abs_mul,abs_of_pos (add_pos q.hw hw),abs_mul,abs_of_pos na,
      abs_mul (θ * j * k 5 * u 3),abs_of_nonneg (mul_nonneg hθ (hS.nonneg u hu 3))] at hi
    apply le_of_mul_le_mul_left _ (add_pos q.hw hw)
    linarith only [hi,mul_le_mul_of_nonneg_left (((h 6).bound u hu).trans e.h) na.le,
      mul_le_mul_of_nonneg_right hb hB.le,mul_le_mul_of_nonneg_left h₃ hθ,
      mul_le_mul_of_nonneg_right hq (mul_pos b.d hB).le,mul_pos hw (mul_pos b.d hB)]
  obtain ⟨hY,hC,hT⟩ := e.donor b hB hk hm hy hS h hp
  have hx₀ := (q.correction h hx).1
  have hu₀ := (q.correction h hu).1
  have aux (v : State) := abs_sub (mixed n γ θ j l v - mixed n γ θ j l y + n * obs y 0 v)
    (mixed n γ θ j l v - mixed n γ θ j l y)
  have ax := aux x
  rw [add_sub_cancel_left,abs_mul,abs_of_pos hn₀,hx'] at ax
  have au := abs_sub (mixed n γ θ j l u - mixed n γ θ j l y + n * obs y 0 u) (n * obs y 0 u)
  rw [add_sub_cancel_right,abs_mul,abs_of_pos hn₀] at au
  apply lt_of_mul_lt_mul_left _ hn₀.le
  linarith only [ax,au,hu',hx₀,hu₀,hY,hC,hT,mul_le_mul_of_nonneg_left h₂ hn₀.le,
    mul_le_mul_of_nonneg_right hn (mul_pos b.d hB).le,mul_pos b.d hB]

end LeanTheory.CRN.Design.Critical.Driven

/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenTight

/-! # Intermediate productive capture ratios -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B v : ℝ}

theorem Mix.middle_stock
    (q : Mix k m y n γ θ j l w β)
    (e : Tight y M B v) (b : Small y R) (hB : 0 < B)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hp : ∀ x ∈ S, x 3 ≤ 2.2 * outside y)
    (hv : v ≤ 0.09) (hn : 25 ≤ n) : M 0 < outside y * B := by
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
  have hr := e.regulator hB hm hy hS h (b.medium hv) hu
  have hθ := mul_nonneg (mul_nonneg q.ht q.hj) (hk 5).le
  have h₃ := mul_le_mul (hp u hu) hr (abs_nonneg _) ((hS.nonneg u hu 3).trans (hp u hu))
  have h₂ : |obs y 0 u| ≤ 0.1 * outside y * B := by
    have hi := (congrArg abs hid).le.trans (abs_add_le _ _)
    rw [abs_mul,abs_of_pos (add_pos q.hw hw),abs_mul,abs_of_pos na,
      abs_mul (θ * j * k 5 * u 3),abs_of_nonneg (mul_nonneg hθ (hS.nonneg u hu 3))] at hi
    apply le_of_mul_le_mul_left _ (add_pos q.hw hw)
    linarith only [hi,mul_le_mul_of_nonneg_left (((h 6).bound u hu).trans e.h) na.le,
      mul_le_mul_of_nonneg_right hb hB.le,mul_le_mul_of_nonneg_left h₃ hθ,
      mul_le_mul_of_nonneg_right hq (mul_pos b.d hB).le,
      mul_pos q.hw (mul_pos b.d hB),mul_pos hw (mul_pos b.d hB)]
  obtain ⟨hY,hC,hT⟩ := e.donor b hB hk hm hy hS h hp hv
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

/-- At the high balance peak the signed free output error forces dissipation. -/
theorem Mix.high_error
    (q : Mix k m y n γ θ j l w β)
    (e : Tight y M B v) (b : Small y R) (hB : 0 < B)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hp : ∀ x ∈ S, x 3 ≤ 2.2 * outside y) (hn : 0 < n) (ho : n * m ≤ k 10)
    (hc : (v = 0.008 ∧ n ≤ 25) ∨ (v = 0.09 ∧ n ≤ 500)) :
    M 4 < v * productPool y * B := by
  let δ := (k 10 - n * m) / (k 9 + k 10 + m)
  have hK := add_pos (add_pos (hk 9) (hk 10)) hm
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr ho) hK.le
  have hδ' : δ ≤ 1 := (div_le_one hK).mpr (by linarith only [hk 9,hm,mul_pos hn hm])
  have hd : δ * (k 9 + k 10 + m) = k 10 - n * m := div_mul_cancel₀ _ hK.ne'
  obtain ⟨x,hx,hx'⟩ := (h 4).attained
  obtain ⟨u,hu,hu',hs⟩ := test_linear hS hx y (high n γ δ) (by unfold high; fun_prop) (by
    intro g z h
    have h' := hasDerivAt_pi.mp h
    exact ((((((h' 3).add (h' 5)).add (h' 6)).add (h' 7)).add
      ((h' 2).const_mul γ)).sub (((h' 0).add (h' 7)).const_mul n)).sub ((h' 7).const_mul δ))
  have hsmall : v ≤ 0.09 := by rcases hc with h'|h' <;> linarith only [h'.1]
  obtain ⟨hY,_,hT⟩ := e.donor b hB hk hm hy hS h hp hsmall
  have hg : 0 ≤ γ := q.hl.trans q.lg
  have corr (z) (hz : z ∈ S) :
      |high n γ δ z - high n γ δ y - obs y 4 z| ≤ M 3 + M 2 + M 6 + n * M 0 := by
    have aux {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (i : Filters.Index) :
        -M i ≤ a * obs y i z ∧ a * obs y i z ≤ M i := by
      rw [← abs_le,abs_mul,abs_of_nonneg ha]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans ((h i).bound z hz)
    have h₁ := aux hg q.g1 2
    have h₂ := aux hδ hδ' 6
    have h₃ := abs_le.mp ((h 3).bound z hz)
    have h₀ := abs_le.mp ((h 0).bound z hz)
    norm_num [high,obs,Filters.read] at h₀ h₁ h₂ h₃ ⊢
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,
      mul_le_mul_of_nonneg_left h₀.1 hn.le,mul_le_mul_of_nonneg_left h₀.2 hn.le]
  by_contra! hv
  have hi : 0.003 * productPool y * B ≤ |obs y 4 u| := by
    have ax := abs_sub (high n γ δ x - high n γ δ y)
      (high n γ δ x - high n γ δ y - obs y 4 x)
    rw [sub_sub_cancel,hx'] at ax
    have au := abs_add_le (high n γ δ u - high n γ δ y - obs y 4 u) (obs y 4 u)
    rw [sub_add_cancel] at au
    rcases hc with ⟨rfl,hn'⟩|⟨rfl,hn'⟩ <;>
      linarith only [ax,au,hu',hv,corr x hx,corr u hu,hY,hT,e.h,
        mul_le_mul_of_nonneg_left e.x hn.le,mul_le_mul_of_nonneg_right hn' (mul_pos b.d hB).le,
        mul_le_mul_of_nonneg_right b.ar hB.le,mul_le_mul_of_nonneg_right b.dx hB.le,
        mul_le_mul_of_nonneg_right b.pr hB.le,mul_pos (hy.1 0) hB]
  obtain ⟨s,hs₀,hs₁⟩ : ∃ s : ℝ, |s| = 1 ∧ s * obs y 4 u = |obs y 4 u| := by
    rcases le_total 0 (obs y 4 u) with h'|h'
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h']⟩
    exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos h']⟩
  rw [← hs₁] at hi
  have low (i : Filters.Index) : -(M i) ≤ s * obs y i u := by
    apply (abs_le.mp _).1
    rw [abs_mul,hs₀,one_mul]
    exact (h i).bound u hu
  have hh : s * obs y 6 u ≤ 0.001 * y 0 * B := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,hs₀,one_mul]
    exact ((h 6).bound u hu).trans e.h
  have ha : s * (u 0 - y 0) ≤ 0.0015 * y 0 * B := by
    have h₀ : s * obs y 0 u ≤ outside y * B := by
      apply le_trans (le_abs_self _)
      rw [abs_mul,hs₀,one_mul]
      exact ((h 0).bound u hu).trans e.x
    have h₆ := low 6
    norm_num [obs,Filters.read] at h₀ h₆
    linarith only [h₀,h₆,e.h,mul_le_mul_of_nonneg_right b.dx hB.le]
  have hy₀ : 0 ≤ s * (u 6 - y 6) := by
    norm_num [obs,Filters.read] at hi hh
    linarith only [hi,hh,mul_le_mul_of_nonneg_right b.ar hB.le,
      mul_le_mul_of_nonneg_right b.pr hB.le,mul_pos (hy.1 0) hB]
  have hf : 0.0015 * (y 3 + y 5 + y 6 + y 7) * B <
      s * (obs y 3 u + obs y 4 u) := by
    have hv' : y 3 + y 5 ≤ outside y := by unfold outside; linarith only [hy.1 1,hy.1 2]
    change 0.0015 * (y 3 + y 5 + y 6 + y 7) * B < _
    have hl := b.pr
    unfold productPool at hi hl
    linarith only [hi,hY,low 3,mul_le_mul_of_nonneg_right hv' hB.le,
      mul_le_mul_of_nonneg_right b.ar hB.le,mul_le_mul_of_nonneg_right b.dx hB.le,
      mul_le_mul_of_nonneg_right hl hB.le,mul_pos (hy.1 0) hB]
  have hz := high_speed (E := E) (R := R) q.hn q.hg hd y
  rw [show velocity k m E R y = 0 from funext hy.2,show high n γ δ 0 = 0 by simp [high]] at hz
  rw [high_speed q.hn q.hg hd] at hs
  have he : m * (y 3 + y 5 + y 6 + y 7) * (s * (u 0 - y 0)) =
      m * y 0 * (s * (obs y 3 u + obs y 4 u)) +
        δ * k 8 * u 0 * y 0 * (s * (u 6 - y 6)) := by
    norm_num [obs,Filters.read]
    linarith only [congrArg (fun t => s * u 0 * t) hz,congrArg (fun t => s * y 0 * t) hs]
  have hpos := add_pos (add_pos (add_pos (hy.1 3) (hy.1 5)) (hy.1 6)) (hy.1 7)
  linarith only [he,mul_le_mul_of_nonneg_left ha (mul_pos hm hpos).le,
    mul_lt_mul_of_pos_left hf (mul_pos hm (hy.1 0)),mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hδ (hk 8).le) (hS.nonneg u hu 0)) (hy.1 0).le) hy₀]

end LeanTheory.CRN.Design.Critical.Driven

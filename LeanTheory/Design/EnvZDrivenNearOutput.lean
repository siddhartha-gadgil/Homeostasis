/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenNearBox

/-! # Sharing the cost of sensor errors at a residual peak -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}

/-- If output reaches its proposed radius, then the residual peak
has a regulator deviation of opposite sign and appreciable magnitude. -/
theorem Mix.near_output
    (q : Mix k m y n γ θ j l w β)
    (e : Near.Errors y M B) (b : Near.Band y R) (hB : 0 < B)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (ha₀ : E ≤ 1.06 * y 0) (hp : ∀ x ∈ S, outside x ≤ 1.34 * outside y) :
    M 4 < productPool y * B := by
  obtain ⟨x,hx,hx'⟩ := (h 4).attained
  obtain ⟨u,hu,hu',hs⟩ := test_linear hS hx y (residual θ j l β)
      (by unfold residual; fun_prop) (by
    intro g v h
    have h' := hasDerivAt_pi.mp h
    exact (((((h' 6).add (h' 7)).sub ((h' 7).const_mul β)).add
      (((h' 3).add (h' 5)).const_mul (1-θ))).add ((h' 5).const_mul (θ*j))).add
        ((h' 2).const_mul l))
  have hP (x) (hx : x ∈ S) : x 3 ≤ 1.9 * outside y := by
    have hi := hp x hx
    change x 1 + x 2 + x 3 + x 5 ≤ _ at hi
    linarith only [hi,b.d,hS.nonneg x hx 1,hS.nonneg x hx 2,hS.nonneg x hx 5]
  obtain ⟨hY,hC,hT⟩ := e.donor b hB hk hm hy hS h hP
  by_contra! hv
  have hi : (productPool y - 22 * outside y - 2.5 * y 7) * B ≤ |obs y 4 u| := by
    have ax := abs_sub (residual θ j l β x - residual θ j l β y)
      (residual θ j l β x - residual θ j l β y - obs y 4 x)
    rw [sub_sub_cancel,hx'] at ax
    have au := abs_add_le (residual θ j l β u - residual θ j l β y - obs y 4 u) (obs y 4 u)
    rw [sub_add_cancel] at au
    linarith only [ax,au,hu',hv,(q.correction h hx).2,(q.correction h hu).2,
      hY,hC,hT,e.h,mul_le_mul_of_nonneg_right b.ar hB.le,
      mul_le_mul_of_nonneg_right b.da hB.le,mul_le_mul_of_nonneg_right b.pr hB.le,
      mul_pos (hy.1 0) hB]
  obtain ⟨s,hs₀,hs₁⟩ : ∃ s : ℝ, |s| = 1 ∧ s * obs y 4 u = |obs y 4 u| := by
    rcases le_total 0 (obs y 4 u) with h'|h'
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h']⟩
    exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos h']⟩
  rw [← hs₁] at hi
  have low (i : Filters.Index) : -(M i) ≤ s * obs y i u := by
    apply (abs_le.mp _).1
    rw [abs_mul,hs₀,one_mul]
    exact (h i).bound u hu
  have ht : u 4 + u 5 + u 6 + u 7 = R := congrFun (hS.totals u hu) 1
  have ht' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hlow : 0.8 * productPool y * B ≤ s * obs y 4 u := by
    linarith only [hi,mul_le_mul_of_nonneg_right b.budget hB.le,
      mul_le_mul_of_nonneg_right b.ar hB.le,mul_le_mul_of_nonneg_right b.pr hB.le,
      mul_pos (hy.1 7) hB,mul_pos (hy.1 0) hB]
  have hr : s * (u 4 - y 4) ≤ 0 := by
    have he : u 4 - y 4 = -(obs y 4 u + obs y 5 u) := by
      norm_num [obs,Filters.read]
      linarith only [ht,ht']
    rw [he]
    linarith only [hlow,low 5,hC,mul_le_mul_of_nonneg_right b.ar hB.le,
      mul_le_mul_of_nonneg_right b.da hB.le,mul_le_mul_of_nonneg_right b.pr hB.le,
      mul_pos (hy.1 0) hB]
  have hf : 0.7 * (productPool y + (y 3 + y 5)) * B <
      s * (obs y 3 u + obs y 4 u) := by
    have hd : y 3 + y 5 ≤ outside y := by unfold outside; linarith only [hy.1 1,hy.1 2]
    linarith only [hlow,hY,low 3,mul_le_mul_of_nonneg_right hd hB.le,
      mul_le_mul_of_nonneg_right b.ar hB.le,mul_le_mul_of_nonneg_right b.da hB.le,
      mul_le_mul_of_nonneg_right b.pr hB.le,mul_pos (hy.1 0) hB]
  have hh : s * obs y 6 u ≤ 1.25 * y 7 * B := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,hs₀,one_mul]
    exact ((h 6).bound u hu).trans e.h
  have ha : -(0.075 * y 0 * B) ≤ s * (u 0 - y 0) := by
    have h₀ := low 0
    norm_num [obs,Filters.read] at h₀ hh
    linarith only [h₀,hh,e.x,mul_le_mul_of_nonneg_right b.budget hB.le,mul_pos b.d hB]
  have hy₀ : (productPool y - 22 * outside y - 3.75 * y 7) * B ≤ s * (u 6 - y 6) := by
    norm_num [obs,Filters.read] at hi hh
    linarith only [hi,hh]
  have hyx : 0.68 * y 0 * y 6 * B ≤ s * (u 0 * u 6 - y 0 * y 6) := by
    obtain ⟨hl,hu₀⟩ := b.lower hk hm hy hS ha₀ hp hu
    have h₁ : y 6 ≤ productPool y := by unfold productPool; linarith only [hy.1 7]
    have h₂ : 8.4 * y 0 ≤ productPool y := by linarith only [b.ar,b.pr]
    have h₃ : 0 < 22 * outside y + 3.75 * y 7 := by
      linarith only [b.d,hy.1 7]
    have hi' : 0.76 * y 0 * productPool y ≤
        u 0 * (productPool y - 22 * outside y - 3.75 * y 7) := by
      linarith only [mul_le_mul_of_nonneg_left hl b.p.le,mul_le_mul_of_nonneg_left hu₀ h₃.le,
        mul_le_mul_of_nonneg_left h₂ b.d.le,mul_le_mul_of_nonneg_left h₂ (hy.1 7).le,
        mul_le_mul_of_nonneg_left b.budget b.p.le,mul_pos b.p b.d,mul_pos b.p (hy.1 7)]
    linarith only [mul_le_mul_of_nonneg_left hy₀ (hS.nonneg u hu 0),
      mul_le_mul_of_nonneg_left ha (hy.1 6).le,mul_le_mul_of_nonneg_right hi' hB.le,
      mul_le_mul_of_nonneg_left h₁ (mul_pos (hy.1 0) hB).le,
      mul_pos (mul_pos (hy.1 0) (hy.1 6)) hB]
  have he := q.output (E := E) (R := R) y
  rw [show velocity k m E R y = 0 from funext hy.2,show residual θ j l β 0 = 0 by
    simp [residual]] at he
  rw [q.output] at hs
  have h₀ : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have h₁ : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals u hu) 0
  have hid : m * (obs y 3 u + obs y 4 u) + β * k 8 * (u 0 * u 6 - y 0 * y 6) =
      -(w * obs y 0 u) + θ * j * k 5 * u 3 * (u 4 - y 4) := by
    norm_num [obs,Filters.read]
    linarith only [hs,he,congrArg (fun t => w * t) h₀,congrArg (fun t => w * t) h₁]
  have hf₀ : w * outside y = m * (productPool y + (y 3 + y 5)) + β * k 8 * y 0 * y 6 := by
    unfold outside productPool
    linarith only [he]
  have hθ := mul_nonneg (mul_nonneg (mul_nonneg q.ht q.hj) (hk 5).le) (hS.nonneg u hu 3)
  linarith only [congrArg (fun t => s * t) hid,congrArg (fun t => t * B) hf₀,
    mul_lt_mul_of_pos_left hf hm,mul_le_mul_of_nonneg_left hyx (mul_pos q.hb (hk 8)).le,
    mul_le_mul_of_nonneg_left hr hθ,mul_le_mul_of_nonneg_left (low 0) q.hw.le,
    mul_le_mul_of_nonneg_left e.x q.hw.le,mul_pos (mul_pos hm hB) b.p,
    mul_pos (mul_pos hm hB) (add_pos (hy.1 3) (hy.1 5))]

end LeanTheory.CRN.Design.Critical.Driven

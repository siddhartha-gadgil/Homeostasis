/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenBalancedFamily

/-! # Two coupled filters with one external input -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

/-- A linear combination of two observations along common lifted paths. -/
theorem joint_peak {α : Type*} [TopologicalSpace α] {S : Set α}
    {u v du dv : α → ℝ} (p : Copy.Center.Pair S u v du dv)
    (hne : S.Nonempty) (g : ℝ) :
    ∃ x ∈ S, (∀ z ∈ S, |v z - g * u z| ≤ |v x - g * u x|) ∧ dv x = g * du x := by
  obtain ⟨x,hx,hmax⟩ := p.compact.exists_isMaxOn hne
    (p.second.sub ((continuousOn_const (c := g)).mul p.first)).abs
  obtain ⟨f,hf,hc,h₁,h₂⟩ := p.path x hx
  refine ⟨x,hx,fun _ hz => hmax hz,sub_eq_zero.mp ?_⟩
  exact stationary (u := fun z => v z - g * u z) (du := fun z => dv z - g * du z) hx
    (fun _ hz => hmax hz) f hf hc (h₂.sub (h₁.const_mul g))

/-- Track a positive two-state filter with transfer function
a(s+P)/((s+P)(s+K)-b). The second input is bounded by P a H. -/
theorem coupled_track {α : Type*} [TopologicalSpace α] {S : Set α}
    {u v z du dv dz : α → ℝ} {U V D H a b P K g : ℝ}
    (p : Copy.Center.Pair S u v du dv) (q : Copy.Center.Pair S u z du dz)
    (hu : Peak S u U) (hv : Peak S v V)
    (hp : 0 < P) (hk : 0 < K) (ha : 0 < a) (hb : 0 ≤ b)
    (hl : 0 < P * K - b) (hg : 0 < g) (he : (P * K - b) * g = P * a)
    (hgain : 4 * (P ^ 2 + b) * g ≤ P * (P * K - b))
    (hd : ∀ x ∈ S, |du x| ≤ D)
    (hf : ∀ x ∈ S, dv x = a * u x + z x - K * v x)
    (hr : ∀ x ∈ S, |dz x + P * z x - b * v x| ≤ P * a * H) :
    V ≤ g * (U+H) ∧ ∀ x ∈ S, |v x - g * u x| ≤ g * H + D / 4 := by
  obtain ⟨x,hx,hx'⟩ := hv.attained
  have hD := (abs_nonneg _).trans (hd x hx)
  constructor
  · obtain ⟨f,hf₀,hc,_,hv'⟩ := p.path x hx
    have hs := stationary (du := dv) hx (fun t ht => (hv.bound t ht).trans hx'.ge)
      f hf₀ hc hv'
    obtain ⟨y,hy,hmax,hy'⟩ := joint_peak q ⟨x,hx⟩ 0
    simp only [zero_mul,sub_zero] at hmax hy'
    have hi := hr y hy
    rw [hy',zero_add] at hi
    have hj := abs_add_le (P*z y - b*v y) (b*v y)
    rw [sub_add_cancel,abs_mul,abs_of_pos hp,abs_mul,abs_of_nonneg hb] at hj
    have hv₀ : K * v x = a * u x + z x := by linarith only [hs,hf x hx]
    have hv₁ := (congrArg abs hv₀).le.trans (abs_add_le _ _)
    rw [abs_mul,abs_of_pos hk,hx',abs_mul,abs_of_pos ha] at hv₁
    apply le_of_mul_le_mul_left _ hl
    linarith only [mul_le_mul_of_nonneg_left hv₁ hp.le,hj,hi,
      mul_le_mul_of_nonneg_left (hmax x hx) hp.le,mul_le_mul_of_nonneg_left (hv.bound y hy) hb,
      mul_le_mul_of_nonneg_left (hu.bound x hx) (mul_pos hp ha).le,
      congrArg (fun t => t * (U+H)) he]
  let r := b*g/P
  have he' : P*r = b*g := mul_div_cancel₀ _ hp.ne'
  have hr' : 0 ≤ r := div_nonneg (mul_nonneg hb hg.le) hp.le
  have he'' : K*g = a+r := by
    apply mul_left_cancel₀ hp.ne'
    linarith only [he,he']
  obtain ⟨y,hy,hv',hy'⟩ := joint_peak p ⟨x,hx⟩ g
  obtain ⟨w,hw,hz',hw'⟩ := joint_peak q ⟨x,hx⟩ r
  have hi : K*(v y - g*u y) = (z y - r*u y) - g*du y := by
    linarith only [hf y hy,hy',congrArg (fun t => t*u y) he'']
  have hj := (congrArg abs hi).le.trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos hk,abs_mul,abs_of_pos hg] at hj
  have ht : P*(z w - r*u w) =
      (dz w + P*z w - b*v w) + b*(v w - g*u w) - r*du w := by
    linarith only [hw',congrArg (fun t => t*u w) he']
  have hi' := (congrArg abs ht).le.trans ((abs_sub _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl))
  rw [abs_mul,abs_of_pos hp,abs_mul b,abs_of_nonneg hb,abs_mul r,abs_of_nonneg hr'] at hi'
  have hg' : 4*(P*g+r) ≤ P*K-b := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hgain,he']
  intro t ht'
  apply (hv' t ht').trans
  apply le_of_mul_le_mul_left _ hl
  linarith only [mul_le_mul_of_nonneg_left hj hp.le,hi',hr w hw,
    mul_le_mul_of_nonneg_left (hz' y hy) hp.le,mul_le_mul_of_nonneg_left (hv' w hw) hb,
    mul_le_mul_of_nonneg_left (hd y hy) (mul_pos hp hg).le,
    mul_le_mul_of_nonneg_left (hd w hw) hr',mul_le_mul_of_nonneg_right hg' hD,
    congrArg (fun t => t*H) he]

end LeanTheory.CRN.Design.Critical.Driven

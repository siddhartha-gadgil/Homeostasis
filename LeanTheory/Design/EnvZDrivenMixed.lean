/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenParallel

/-! # Matching the two branches of the sensor cycle -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}

/-- Mixing coefficients and the common production rate per non-ADP sensor. -/
structure Mix (k : Fin 11 → ℝ) (m : ℝ) (y : State) (n γ θ j l w β : ℝ) : Prop where
  hn : n * k 1 = γ * k 2
  hg : γ * (k 3 + k 4 + m) = k 4
  g1 : γ ≤ 1
  ht : 0 ≤ θ
  t1 : θ ≤ 1
  hj : 0 ≤ j
  j1 : j ≤ 1
  hl : 0 ≤ l
  lg : l ≤ γ
  hw : 0 < w
  hb : 0 < β
  b1 : β ≤ 1
  be : β * (k 9 + k 10 + m) = k 10
  je : j * (k 5 * y 4 + k 6 + k 7 + m) = k 7
  wc : l * k 2 = w
  wt : (1 - θ) * k 4 - l * (k 3 + k 4 + m) = w
  wu : θ * (m + j * (k 5 * y 4)) = w
  flux : w * (y 1 + y 2 + y 3 + y 5) = k 4 * y 2

theorem mixing (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) :
    ∃ γ θ j l w β, Mix k m y (loadRatio k m) γ θ j l w β := by
  let d := k 3 + k 4 + m
  let γ := k 4 / d
  let j := k 7 / (k 5 * y 4 + k 6 + k 7 + m)
  let θ := (y 3 + y 5) / (y 1 + y 2 + y 3 + y 5)
  let l := (1 - θ) * (k 4 / (k 2 + d))
  let w := l * k 2
  have hs := add_pos (hy.1 1) (hy.1 2)
  have hu := add_pos (hy.1 3) (hy.1 5)
  have hD := add_pos (add_pos hs (hy.1 3)) (hy.1 5)
  have hd : 0 < d := add_pos (add_pos (hk 3) (hk 4)) hm
  have hK := add_pos (add_pos (hk 9) (hk 10)) hm
  have hL := add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 4)) (hk 6)) (hk 7)) hm
  have ht : 0 < θ := div_pos hu hD
  have ht' : θ < 1 := (div_lt_one hD).mpr (by linarith only [hs])
  have h₀ := div_pos (hk 4) (add_pos (hk 2) hd)
  have hl : 0 < l := mul_pos (sub_pos.mpr ht') h₀
  have hw : 0 < w := mul_pos hl (hk 2)
  have hj : j * (k 5 * y 4 + k 6 + k 7 + m) = k 7 := div_mul_cancel₀ _ hL.ne'
  have hd' : (1 - θ) * k 4 - l * d = w := by
    unfold w l
    linarith only [congrArg (fun t => (1 - θ) * t)
      (div_mul_cancel₀ (k 4) (add_pos (hk 2) hd).ne')]
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₂ h₃ h₅
  have he : k 2 * y 1 = d * y 2 := by unfold d; linarith only [h₂]
  have hw' : w * (y 1 + y 2) = (1 - θ) * (k 4 * y 2) := by
    unfold w at *
    linarith only [congrArg (fun t => t * y 2) hd',congrArg (fun t => l * t) he]
  have hθ : θ * (y 1 + y 2 + y 3 + y 5) = y 3 + y 5 := div_mul_cancel₀ _ hD.ne'
  have hf : w * (y 1 + y 2 + y 3 + y 5) = k 4 * y 2 := by
    apply mul_left_cancel₀ hs.ne'
    linarith only [congrArg (fun t => (y 1 + y 2 + y 3 + y 5) * t) hw',
      congrArg (fun t => t * (k 4 * y 2)) hθ]
  have hg : (m + j * (k 5 * y 4)) * (y 3 + y 5) = k 4 * y 2 := by
    linarith only [h₃,h₅,congrArg (fun t => j * t) h₅,congrArg (fun t => t * y 5) hj]
  refine ⟨γ,θ,j,l,w,k 10 / (k 9 + k 10 + m),(load_eq hk hm hy).2.1,
    div_mul_cancel₀ _ hd.ne',(div_le_one hd).mpr ?_,ht.le,ht'.le,(div_pos (hk 7) hL).le,
    (div_le_one hL).mpr ?_,hl.le,?_,hw,div_pos (hk 10) hK,(div_le_one hK).mpr ?_,
    div_mul_cancel₀ _ hK.ne',hj,rfl,hd',?_,hf⟩
  · unfold d
    linarith only [hk 3,hm]
  · linarith only [mul_pos (hk 5) (hy.1 4),hk 6,hm]
  · have hi : k 4 / (k 2 + d) ≤ γ :=
      div_le_div_of_nonneg_left (hk 4).le hd (by linarith only [hk 2])
    unfold l
    linarith only [hi,mul_pos ht h₀]
  · linarith only [hk 9,hm]
  apply mul_right_cancel₀ hD.ne'
  linarith only [hg,hf,congrArg (fun t => (m + j * (k 5 * y 4)) * t) hθ]

/-- Weighted deviation of sensor stock, before centering. -/
def mixed (n γ θ j l : ℝ) (x : State) :=
  θ * (x 3 + x 5 - j * x 5) + (γ - l) * x 2 - n * (x 0 + x 7)

/-- The complementary regulator observable. -/
def residual (θ j l β : ℝ) (x : State) :=
  x 6 + x 7 - β * x 7 + (1 - θ) * (x 3 + x 5) + θ * j * x 5 + l * x 2


theorem Mix.source (q : Mix k m y n γ θ j l w β) (x : State) :
    (1 - θ) * k 4 * x 2 + l * (k 2 * x 1 - (k 3 + k 4 + m) * x 2) +
      θ * ((m + j * (k 5 * x 4)) * x 3 + (m + j * (k 5 * y 4)) * x 5) =
      w * (x 1 + x 2 + x 3 + x 5) + θ * j * k 5 * x 3 * (x 4 - y 4) := by
  linarith only [congrArg (fun t => t * x 1) q.wc,congrArg (fun t => t * x 2) q.wt,
    congrArg (fun t => t * (x 3 + x 5)) q.wu]

theorem Mix.stock (q : Mix k m y n γ θ j l w β) (x : State) :
    mixed n γ θ j l (velocity k m E R x) =
    n * ((k 0 + m) * x 0 + m * x 7) - w * (x 1 + x 2 + x 3 + x 5) -
      θ * j * k 5 * x 3 * (x 4 - y 4) := by
  norm_num [velocity,envz_field,mixed]
  linarith only [q.source x,congrArg (fun t => t * x 1) q.hn,
    congrArg (fun t => t * x 2) q.hg,congrArg (fun t => θ * t * x 5) q.je]

theorem Mix.output (q : Mix k m y n γ θ j l w β) (x : State) :
    residual θ j l β (velocity k m E R x) =
    w * (x 1 + x 2 + x 3 + x 5) + θ * j * k 5 * x 3 * (x 4 - y 4) -
      m * (x 3 + x 5 + x 6 + x 7) - β * k 8 * x 0 * x 6 := by
  norm_num [velocity,envz_field,residual]
  linarith only [q.source x,congrArg (fun t => θ * t * x 5) q.je,
    congrArg (fun t => t * x 7) q.be]

theorem mixed_peak (hS : Core k m E R S) {x : State} (hx : x ∈ S) (n γ θ j l : ℝ) :
    ∃ v ∈ S, mixed n γ θ j l x ≤ mixed n γ θ j l v ∧
      mixed n γ θ j l (velocity k m E R v) = 0 := by
  apply peak_linear hS hx _ (by unfold mixed; fun_prop)
  intro g v h
  have h' := hasDerivAt_pi.mp h
  exact (((((h' 3).add (h' 5)).sub ((h' 5).const_mul j)).const_mul θ).add
    ((h' 2).const_mul (γ-l))).sub (((h' 0).add (h' 7)).const_mul n)

end LeanTheory.CRN.Design.Critical.Driven

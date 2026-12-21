/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZADPStock

/-! # Controlling the sensor population outside the ADP branch -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Filters

open Phase Sensor Set Filter

variable {k : Fin 11 → ℝ} {m E R r : ℝ} {S : Set State} {x : State}

theorem peak_linear (hS : Core k m E R S) (hx : x ∈ S) (L : State → ℝ)
    (hc : Continuous L)
    (hd : ∀ g : ℝ → State, ∀ v, HasDerivAt g v 0 →
      HasDerivAt (fun t => L (g t)) (L v) 0) :
    ∃ z ∈ S, L x ≤ L z ∧ L (velocity k m E R z) = 0 := by
  obtain ⟨z,hz,he⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩ hc.continuousOn
  obtain ⟨g,hg,hcl,hg'⟩ := hS.lift z hz
  refine ⟨z,hz,he hx,?_⟩
  have hp : IsLocalMax (fun t => L (g t)) 0 := by
    apply Eventually.of_forall
    intro t
    change L (g t) ≤ L (g 0)
    rw [hg]
    exact he (hcl t)
  rw [← hg]
  exact hp.hasDerivAt_eq_zero (hd g _ (hg' 0))

/-- A growth-dependent lower bound for the substrate of phosphotransfer. -/
theorem free_floor (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hS : Core k m E R S) (hx : x ∈ S)
    (hr : Sensor.ratio k * (k 0 + m) * E ≤ m * (R - r)) : r ≤ x 4 := by
  let α := Sensor.ratio k
  let θ := k 4 / (k 3 + k 4)
  let L := fun y : State => θ * y 2 + y 3 + y 5 + y 6 + y 7 - α * (y 0 + y 7)
  obtain ⟨z,hz,hle,he⟩ := peak_linear hS hx L (by unfold L; fun_prop) (by
    intro g v hg
    have h := hasDerivAt_pi.mp hg
    exact (((((h 2).const_mul θ).add (h 3)).add (h 5)).add (h 6) |>.add (h 7)).sub
      (((h 0).add (h 7)).const_mul α))
  have hθ : 0 < θ := div_pos (hk 4) (add_pos (hk 3) (hk 4))
  have hα : 0 < α := div_pos (mul_pos (hk 2) (hk 4)) (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have h₁ : θ * (k 3 + k 4) = k 4 := div_mul_cancel₀ _ (add_pos (hk 3) (hk 4)).ne'
  have h₂ : α * k 1 = θ * k 2 := by
    have hb := hk 1
    have hd := add_pos (hk 3) (hk 4)
    unfold α Sensor.ratio θ
    field_simp
  have eq : m * L z = α * k 0 * z 0 - k 10 * z 7 := by
    norm_num [L,velocity,envz_field] at he
    unfold L
    linarith only [he,congrArg (fun a => a * z 2) h₁,congrArg (fun a => a * z 1) h₂]
  have hez : z 0 + z 1 + z 2 + z 3 + z 5 + z 7 = E := congrFun (hS.totals _ hz) 0
  have hex : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals _ hx) 0
  have htx : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals _ hx) 1
  have h₃ : z 0 ≤ E := by
    linarith [hS.nonneg z hz 1,hS.nonneg z hz 2,hS.nonneg z hz 3,hS.nonneg z hz 5,hS.nonneg z hz 7]
  have h₄ : R - x 4 - α * E ≤ L x := by
    have ht : x 0 + x 7 ≤ E := by
      linarith [hS.nonneg x hx 1,hS.nonneg x hx 2,hS.nonneg x hx 3,hS.nonneg x hx 5]
    unfold L
    linarith only [htx,mul_le_mul_of_nonneg_left ht hα.le,hS.nonneg x hx 3,
      mul_nonneg hθ.le (hS.nonneg x hx 2)]
  change α * (k 0 + m) * E ≤ _ at hr
  apply le_of_mul_le_mul_left _ hm
  linarith only [hr,eq,mul_le_mul_of_nonneg_left (h₄.trans hle) hm.le,
    mul_le_mul_of_nonneg_left h₃ (mul_pos hα (hk 0)).le,mul_nonneg (hk 10).le (hS.nonneg z hz 7)]


/-- Linear inequalities certifying return to the ADP branch. The free
sensor has weight one, the other three weights are t,p,c. -/
structure ReturnBound (k : Fin 11 → ℝ) (r v t p c : ℝ) : Prop where
  ht : 1 ≤ t
  hc : 1 ≤ c
  hp : c ≤ p
  free : v + k 2 * (t - 1) ≤ k 1
  atp : v * t ≤ k 3 * (t - 1) + k 4 * (t - p)
  bind : v * p ≤ k 5 * r * (p - c)
  exit : v * c + k 6 * (p - c) ≤ k 7 * (c - 1)

/-- A uniform bound on occupancy of the four states outside the ADP branch. -/
theorem outside_of_floor {v t p c : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hS : Core k m E R S) (hx : x ∈ S)
    (hr : ∀ z ∈ S, r ≤ z 4)
    (hv : 0 < v) (h : ReturnBound k r v t p c) :
    (m + v) * (E - (x 0 + x 7)) ≤ (k 0 + m) * E := by
  let L := fun y : State => y 1 + t * y 2 + p * y 3 + c * y 5
  obtain ⟨z,hz,hle,he⟩ := peak_linear hS hx L (by unfold L; fun_prop) (by
    intro g w hg
    have d := hasDerivAt_pi.mp hg
    exact (((d 1).add ((d 2).const_mul t)).add ((d 3).const_mul p)).add ((d 5).const_mul c))
  have hu := hr z hz
  have hn := hS.nonneg z hz
  have hy := hS.nonneg x hx
  have hez : z 0 + z 1 + z 2 + z 3 + z 5 + z 7 = E := congrFun (hS.totals _ hz) 0
  have hex : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals _ hx) 0
  have h₁ : z 0 ≤ E := by linarith [hn 1,hn 2,hn 3,hn 5,hn 7]
  have h₂ : E - (x 0 + x 7) ≤ L x := by
    unfold L
    linarith only [hex,mul_le_mul_of_nonneg_right h.ht (hy 2),
      mul_le_mul_of_nonneg_right (h.hc.trans h.hp) (hy 3),mul_le_mul_of_nonneg_right h.hc (hy 5)]
  apply (mul_le_mul_of_nonneg_left (h₂.trans hle) (add_nonneg hm hv.le)).trans
  have hb := h.bind.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (hk 5).le) (sub_nonneg.mpr h.hp))
  norm_num [L,velocity,envz_field] at he
  unfold L
  linarith only [he,mul_le_mul_of_nonneg_left h₁ (hk 0).le,
    mul_le_mul_of_nonneg_right h.free (hn 1),mul_le_mul_of_nonneg_right h.atp (hn 2),
    mul_le_mul_of_nonneg_right hb (hn 3),mul_le_mul_of_nonneg_right h.exit (hn 5)]

theorem outside {v t p c : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hS : Core k m E R S) (hx : x ∈ S)
    (hr : Sensor.ratio k * (k 0 + m) * E ≤ m * (R - r))
    (hv : 0 < v) (h : ReturnBound k r v t p c) :
    (m + v) * (E - (x 0 + x 7)) ≤ (k 0 + m) * E := by
  exact outside_of_floor hk hm.le hS hx (fun _ hz => free_floor hk hm hS hz hr) hv h

end LeanTheory.CRN.Design.Critical.Filters

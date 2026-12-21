/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenRelativeFamily

/-! # Signed extrema of the nucleotide contrast -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- High free output can occupy at most one eighth of the peak ADP
stock under the indicated comparison of equilibrium pools. -/
theorem complex_ceiling (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hh : 7 * R * y 7 ≤ y 0 * y 6) {X : ℝ}
    (hu : ∀ v ∈ S, v 0 + v 7 ≤ X) {x : State} (hx : x ∈ S) :
    8 * x 7 ≤ X := by
  let Q := k 9 + k 10 + m
  have hQ : 0 < Q := add_pos (add_pos (hk 9) (hk 10)) hm
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have ha : 7 * k 8 * R ≤ Q := by
    apply le_of_mul_le_mul_right _ (hy.1 7)
    unfold Q
    linarith only [h₇,mul_le_mul_of_nonneg_left hh (hk 8).le]
  obtain ⟨v,hv,hl,hs⟩ := peak_linear hS hx (fun z => z 7) (by fun_prop)
    (fun _ _ h => hasDerivAt_pi.mp h 7)
  have ht : v 4 + v 5 + v 6 + v 7 = R := congrFun (hS.totals v hv) 1
  have hn := hS.nonneg v hv
  have hb : v 6 ≤ R := by linarith only [ht,hn 4,hn 5,hn 7]
  norm_num [velocity,envz_field] at hs
  have hi : 7 * v 7 ≤ v 0 := by
    apply le_of_mul_le_mul_left _ hQ
    have hd := mul_le_mul_of_nonneg_right ha (hn 0)
    unfold Q at hd ⊢
    linarith only [hd,hs,mul_le_mul_of_nonneg_left hb (mul_nonneg (hk 8).le (hn 0))]
  linarith only [hi,hl,hu v hv]

/-- At a maximum of the ADP stock use the signed maximum of the
contrast. The sign of the nucleotide exit difference selects the
useful representation of its derivative. -/
theorem signed_ceiling (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hh : 7 * R * y 7 ≤ y 0 * y 6) {x : State} (hx : x ∈ S) :
    let X := x 0 + x 7
    let d := k 3 + k 4 + m
    (k 0 ≤ k 3 + k 4 →
      (0.875 * (k 0 + m) * (k 2 + d) + k 1 * d) * X ≤ k 1 * d * E) ∧
    (k 3 + k 4 ≤ k 0 → 0.875 * k 2 * X ≤ k 1 * E) := by
  intro X d
  obtain ⟨u,hu,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩
    (show Continuous (fun v : State => v 0 + v 7) by fun_prop).continuousOn
  let U := u 0 + u 7
  have hU : 0 ≤ U := add_nonneg (hS.nonneg u hu 0) (hS.nonneg u hu 7)
  have hb (v) (hv : v ∈ S) : 8 * v 7 ≤ U :=
    complex_ceiling hk hm hy hS hh (fun _ hz => hmax hz) hv
  obtain ⟨g,hg,hcl,hd⟩ := hS.lift _ hu
  have hloc : IsLocalMax (fun t => g t 0 + g t 7) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change g t 0 + g t 7 ≤ g 0 0 + g 0 7
    rw [hg]
    exact hmax (hcl t)
  have dh := hasDerivAt_pi.mp (hd 0)
  have hs := hloc.hasDerivAt_eq_zero ((dh 0).add (dh 7))
  rw [hg] at hs
  let Z := fun z : State => k 2 * (z 0 + z 7) - k 1 * z 2
  obtain ⟨v,hv,hl,ht⟩ := peak_linear hS hu Z (by unfold Z; fun_prop) (by
    intro p w h
    have h' := hasDerivAt_pi.mp h
    exact (((h' 0).add (h' 7)).const_mul _).sub ((h' 2).const_mul _))
  have he : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals u hu) 0
  unfold Z at ht
  norm_num [velocity,envz_field] at hs ht
  have hi : (k 0 + m + k 1 + k 2) * U ≤ Z v + k 1 * E + k 0 * u 7 := by
    unfold U
    have hz : k 2 * (u 0 + u 7) - k 1 * u 2 ≤ Z v := hl
    linarith only [hz,hs,congrArg (fun t => k 1 * t) he,
      mul_nonneg (hk 1).le (add_nonneg (hS.nonneg u hu 3) (hS.nonneg u hu 5))]
  have hx' : X ≤ U := hmax hx
  have hd' : 0 < d := add_pos (add_pos (hk 3) (hk 4)) hm
  constructor
  · intro ha
    have hz : d * Z v ≤ k 2 * (k 3 + k 4 - k 0) * U + k 0 * k 2 * v 7 := by
      have hu' : v 0 + v 7 ≤ U := hmax hv
      unfold d Z
      linarith only [ht,mul_le_mul_of_nonneg_left hu'
        (mul_nonneg (hk 2).le (sub_nonneg.mpr ha))]
    have hγ := mul_le_mul_of_nonneg_left hx' (show 0 ≤
      0.875 * (k 0 + m) * (k 2 + d) + k 1 * d by
        have := hk 0; have := hk 1; have := hk 2; positivity)
    have hδ := mul_le_mul_of_nonneg_left hi hd'.le
    have h₀ := mul_le_mul_of_nonneg_left (hb u hu) (mul_pos (hk 0) hd').le
    have h₁ := mul_nonneg (mul_pos hm (add_pos (hk 2) hd')).le hU
    unfold d at hz hγ hδ h₀ h₁ ⊢
    linarith only [hz,hγ,hδ,h₀,h₁,mul_le_mul_of_nonneg_left (hb v hv) (mul_pos (hk 0) (hk 2)).le]
  intro ha
  have hz : Z v ≤ k 2 * v 7 := by
    apply le_of_mul_le_mul_left _ (add_pos (hk 0) hm)
    unfold Z
    linarith only [ht,mul_nonneg (mul_nonneg (hk 1).le (sub_nonneg.mpr ha)) (hS.nonneg v hv 2),
      mul_nonneg (mul_pos hm (hk 2)).le (hS.nonneg v hv 7)]
  linarith only [hi,hz,mul_le_mul_of_nonneg_left (hb v hv) (hk 2).le,
    mul_le_mul_of_nonneg_left (hb u hu) (hk 0).le,mul_nonneg (hk 0).le hU,
    mul_nonneg hm.le hU,mul_nonneg (hk 1).le hU,mul_le_mul_of_nonneg_left hx' (hk 2).le]

/-- For slower release, saturation is controlled by steady free ADP-bound
EnvZ. For faster release only the product with competition is needed. -/
theorem ceiling_cases (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hh : 7 * R * y 7 ≤ y 0 * y 6) (hl : y 7 ≤ 0.04 * y 0)
    (hu : y 3 + y 5 ≤ 0.04 * y 0) {x : State} (hx : x ∈ S) :
    (k 0 ≤ k 3 + k 4 → x 0 + x 7 ≤ 1.2 * y 0) ∧
    (k 3 + k 4 ≤ k 0 → Sensor.ratio k * (x 0 + x 7) ≤ 1.2 * E) := by
  obtain ⟨hs,hf⟩ := signed_ceiling hk hm hy hS hh hx
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hE : 0 < E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  constructor
  · intro ha
    let d := k 3 + k 4 + m
    have hd : 0 < d := add_pos (add_pos (hk 3) (hk 4)) hm
    have h₀ := hy.2 0
    have h₂ := hy.2 2
    have h₇ := hy.2 7
    norm_num [envz_field] at h₀ h₂ h₇
    have hi : k 1 * y 1 ≤ 1.04 * (k 0 + m) * y 0 := by
      linarith only [h₀,h₇,mul_le_mul_of_nonneg_left hl hm.le,mul_pos (hk 0) (hy.1 0)]
    have ht : k 1 * d * (y 1 + y 2) = (k 2 + d) * (k 1 * y 1) := by
      unfold d
      linarith only [congrArg (fun t => k 1 * t) h₂]
    have hb : E ≤ y 1 + y 2 + 1.2 * y 0 := by linarith only [he,hl,hu,hy.1 0]
    have hg := mul_pos (add_pos (hk 0) hm) (add_pos (hk 2) hd)
    apply le_of_mul_le_mul_left _ (add_pos (mul_pos (by norm_num : (0:ℝ) < 0.875) hg)
      (mul_pos (hk 1) hd))
    have hm' := hs ha
    change (0.875 * (k 0 + m) * (k 2 + d) + k 1 * d) * (x 0 + x 7) ≤ k 1 * d * E at hm'
    linarith only [hm',ht,mul_le_mul_of_nonneg_left hi (add_pos (hk 2) hd).le,
      mul_le_mul_of_nonneg_left hb (mul_pos (hk 1) hd).le,mul_pos hg (hy.1 0)]
  intro ha
  unfold Sensor.ratio
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))]
  linarith only [mul_le_mul_of_nonneg_left (hf ha) (hk 4).le,
    mul_pos (mul_pos hE (hk 1)) (hk 3),mul_pos (mul_pos hE (hk 1)) (hk 4)]

end LeanTheory.CRN.Design.Critical.Driven

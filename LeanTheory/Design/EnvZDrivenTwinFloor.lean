/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenTwinStock

/-! # Free regulator control from opposing stock bounds -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- The two stock bounds control supply and removal at the same time. -/
theorem twin_floor (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hu : 100 * (y 3 + y 5) ≤ y 6 + y 7)
    (ha : ∀ v ∈ S, 0.616 * y 0 ≤ v 0)
    (ht : ∀ v ∈ S, E - (v 0 + v 7) ≤ 1.31 * (y 1 + y 2))
    {x : State} (hx : x ∈ S) : 0.42 * y 4 ≤ x 4 := by
  let β := k 10 / (k 9 + k 10 + m)
  have hK := add_pos (add_pos (hk 9) (hk 10)) hm
  have hb : 0 < β := div_pos (hk 10) hK
  have hb' : β ≤ 1 := (div_le_one hK).mpr (by linarith only [hk 9,hm])
  have he : β * (k 9 + k 10 + m) = k 10 := div_mul_cancel₀ _ hK.ne'
  obtain ⟨v,hv,hl,hs⟩ := peak_linear hS hx
    (fun z => z 3 + z 5 + z 6 + z 7 - β * z 7) (by fun_prop) (by
      intro g w h
      have h' := hasDerivAt_pi.mp h
      exact ((((h' 3).add (h' 5)).add (h' 6)).add (h' 7)).sub ((h' 7).const_mul β))
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₇ := hy.2 7
  norm_num [envz_field,velocity] at hs h₃ h₅ h₇
  have hf : k 4 * y 2 = m * (y 6 + y 7 + y 3 + y 5) + k 10 * y 7 := by
    linarith only [h₃,h₅,GrowingPair.flux hy]
  have hi : β * k 8 * y 0 * y 6 = k 10 * y 7 := by
    linarith only [congrArg (fun t => β * t) h₇,congrArg (fun t => t * y 7) he]
  have hj : k 4 * v 2 = m * (v 3 + v 5 + v 6 + v 7) + β * k 8 * v 0 * v 6 := by
    linarith only [hs,congrArg (fun t => t * v 7) he]
  obtain ⟨w,hw,hw',hs'⟩ := peak_linear hS hv (fun z => z 2) (by fun_prop)
    (fun _ _ h => hasDerivAt_pi.mp h 2)
  have hew : w 0 + w 1 + w 2 + w 3 + w 5 + w 7 = E := congrFun (hS.totals w hw) 0
  norm_num [envz_field,velocity] at hs'
  have h₂ := hy.2 2
  norm_num [envz_field] at h₂
  have hT : v 2 ≤ 1.31 * y 2 := by
    apply hw'.trans
    apply le_of_mul_le_mul_left _ (add_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) hm)
    have h₀ : w 1 + w 2 ≤ 1.31 * (y 1 + y 2) := by
      linarith only [ht w hw,hew,hS.nonneg w hw 3,hS.nonneg w hw 5]
    linarith only [hs',h₂,mul_le_mul_of_nonneg_left h₀ (hk 2).le]
  have nv := hS.nonneg v hv
  have hy' : v 6 ≤ 2.15 * (y 6 + y 7) := by
    by_contra! h
    have hw₀ : 2.15 * y 6 ≤ v 6 := by linarith only [h,hy.1 7]
    have hc := mul_le_mul_of_nonneg_left
      (mul_le_mul (ha v hv) hw₀ (mul_pos (by norm_num) (hy.1 6)).le (nv 0))
      (mul_pos hb (hk 8)).le
    linarith only [hi,hj,hf,hc,mul_le_mul_of_nonneg_left hT (hk 4).le,
      mul_lt_mul_of_pos_left h hm,mul_le_mul_of_nonneg_left hu hm.le,
      mul_pos hm (add_pos (hy.1 6) (hy.1 7)),mul_pos (hk 10) (hy.1 7),
      mul_nonneg hm.le (add_nonneg (add_nonneg (nv 3) (nv 5)) (nv 7))]
  have nx := hS.nonneg x hx
  have hev : v 0 + v 1 + v 2 + v 3 + v 5 + v 7 = E := congrFun (hS.totals v hv) 0
  have hex : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have hrx : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hry : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  linarith only [hl,hy',hp,hr,hE,hev,hex,hrx,hry,hy.1 5,nv 0,nv 1,nv 2,
    nx 0,nx 1,nx 2,nx 3,nx 5,mul_nonneg hb.le (nv 7),mul_le_mul_of_nonneg_right hb' (nx 7)]

/-- No kinetic ordering, rate bound or flux comparison. The two
occupancy tests and relative protein and output abundances suffice. -/
theorem cascade_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hh : 20 * (y 3 + y 5) ≤ y 1 + y 2)
    (hx : 8 * R * (y 7 + 2 * (y 3 + y 5)) ≤ y 0 * (y 6 + y 7)) :
    Global k m E R := by
  have hR : 0 < R := by linarith only [hr,hE]
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hd : 8 * R * y 7 ≤ y 0 * (y 6 + y 7) := by
    linarith only [hx,mul_pos hR (add_pos (hy.1 3) (hy.1 5))]
  have hu : y 3 + y 5 ≤ 0.04 * y 0 := by
    apply le_of_mul_le_mul_left _ hR
    linarith only [hx,mul_le_mul_of_nonneg_left hp (hy.1 0).le,
      mul_pos hR (hy.1 7),mul_pos hR (hy.1 0)]
  have hl : y 7 ≤ 0.04 * y 0 := by
    apply le_of_mul_le_mul_left _ hR
    linarith only [hd,mul_le_mul_of_nonneg_left hp (hy.1 0).le,mul_pos hR (hy.1 0)]
  have hi : 7 * R * y 7 ≤ y 0 * y 6 := by
    have ha : y 0 ≤ R := by linarith only [he,hr,hE,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    linarith only [hd,mul_le_mul_of_nonneg_right ha (hy.1 7).le]
  apply attenuated_floor hk hm hE hy hr hp hh hx
  intro S hS x hz
  have relax (ht : 0.5 * y 4 ≤ x 4) : 0.42 * y 4 ≤ x 4 := by linarith only [ht,hy.1 4]
  rcases le_total (k 10 * y 7) (0.25 * m * R) with ho|ho
  · exact relax <| modest_floor hk hm hE hy hS hr hp
      (by linarith only [hl,hy.1 1,hy.1 2,hy.1 7]) ho hz
  rcases le_total (k 0) (k 3 + k 4) with ha|ha
  · have hs (v) (hv : v ∈ S) : v 0 + v 7 ≤ 1.2 * y 0 :=
      (ceiling_cases hk hm hy hS hi hl hu hv).1 ha
    by_cases hc : Sensor.ratio k * y 0 ≤ 0.24 * R
    · have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
        (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
      apply relax
      apply potential_floor hk hm hy hS hr hp _ _ hz
      · intro v hv
        linarith only [hs v hv,hy.1 0]
      intro v hv
      linarith only [hc,hR,mul_le_mul_of_nonneg_left (hs v hv) hα.le]
    obtain ⟨hn,_,ht,hla⟩ := load_eq hk hm hy
    let n := loadRatio k m
    have hh₀ : 7 * E ≤ n * y 0 := by
      change Sensor.ratio k * y 0 ≤ n * y 0 + y 2 at hla
      linarith only [hc,hla,hr,hE,he,hy.1 0,hy.1 1,hy.1 3,hy.1 5,hy.1 7]
    have ho' : n * m ≤ k 10 := by
      have h₃ := hy.2 3
      have h₅ := hy.2 5
      norm_num [envz_field] at h₃ h₅
      have hf : k 4 * y 2 = m * (y 6 + y 7 + y 3 + y 5) + k 10 * y 7 := by
        linarith only [h₃,h₅,GrowingPair.flux hy]
      have hb : y 3 + y 5 ≤ E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 7]
      apply le_of_mul_le_mul_right _ (hy.1 7)
      change k 4 * y 2 = n * ((k 0 + m) * y 0 + m * y 7) at ht
      change 0 < n at hn
      linarith only [ht,hf,ho,mul_le_mul_of_nonneg_left hp hm.le,
        mul_le_mul_of_nonneg_left hb hm.le,mul_le_mul_of_nonneg_left hr hm.le,
        mul_le_mul_of_nonneg_left hl (mul_pos hn hm).le,
        mul_pos (mul_pos hn (hk 0)) (hy.1 0),mul_pos (hk 10) (hy.1 7),mul_pos hm hE]
    have hstock (v) (hv : v ∈ S) := twin_stock hk hm hE hy hS hr hp hh hl
      (fun z h => by linarith only [hs z h,hS.nonneg z h 7]) hh₀ ho' hv
    have hlow (v) (hv : v ∈ S) : 0.616 * y 0 ≤ v 0 := by
      have hb := complex_ceiling hk hm hy hS hi hs hv
      linarith only [hb,(hstock v hv).1]
    have hsmall : 100 * (y 3 + y 5) ≤ y 6 + y 7 := by
      have hb : 35 * y 0 ≤ R := by linarith only [hr,he,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
      apply le_of_mul_le_mul_left _ hR
      linarith only [hx,mul_le_mul_of_nonneg_right hb (add_pos (hy.1 6) (hy.1 7)).le,
        mul_pos hR (hy.1 7),mul_pos hR (add_pos (hy.1 3) (hy.1 5))]
    exact twin_floor hk hm hE hy hS hr hp hsmall hlow (fun v hv => (hstock v hv).2) hz
  have hs {T : Set State} (hT : Core k m E R T) (v) (hv : v ∈ T) :
      Sensor.ratio k * (v 0 + v 7) ≤ 1.2 * E :=
    (ceiling_cases hk hm hy hT hi hl hu hv).2 ha
  rcases le_total (1.2 * E) (y 6) with hy'|hy'
  · exact relax <| wide_floor hk hm hE hy hS hr hp ho hs hy' hz
  exact relax <| narrow_floor hk hm hE hy hS hr ho hy' hz (hs hS x hz)

/-- The previous donor test follows by weakening its numerical constant. -/
theorem donor_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hh : 120 * (y 3 + y 5) ≤ y 1 + y 2)
    (hx : 8 * R * (y 7 + 2 * (y 3 + y 5)) ≤ y 0 * (y 6 + y 7)) :
    Global k m E R := by
  exact cascade_global hk hm hE hy hr hp (by linarith only [hh,hy.1 3,hy.1 5]) hx

/-- The previous joint test implies the donor-only test. -/
theorem pools_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hh : 60 * (y 7 + 2 * (y 3 + y 5)) ≤ y 1 + y 2)
    (hx : 8 * R * (y 7 + 2 * (y 3 + y 5)) ≤ y 0 * (y 6 + y 7)) :
    Global k m E R := by
  exact donor_global hk hm hE hy hr hp (by linarith only [hh,hy.1 7]) hx

end LeanTheory.CRN.Design.Critical.Driven

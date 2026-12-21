/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCeiling

/-! # Regulator availability under fast ADP release -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- A bound on competition times ADP stock limits the full excursion
of free regulator via the compensated output. -/
theorem wide_floor (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ho : 0.25 * m * R ≤ k 10 * y 7)
    (hc : ∀ {T : Set State}, Core k m E R T → ∀ x ∈ T,
      Sensor.ratio k * (x 0 + x 7) ≤ 1.2 * E)
    (hy' : 1.2 * E ≤ y 6) {x : State} (hx : x ∈ S) :
    0.5 * y 4 ≤ x 4 := by
  have ty := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ty 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun ty 1
  have h₇ : y 7 ≤ E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5]
  have hstat := stationary_core hy ty
  have hs : Sensor.ratio k * (y 0 + y 7) ≤ y 6 := (hc hstat y rfl).trans hy'
  obtain ⟨l⟩ := occupied_potential k m E R y hk hm.le hy hs
  let q := freeze k y hk hy.1
  have hK : k 10 ≤ q.K := le_add_of_nonneg_left (hk 9).le
  have heq := potential_rate k m E R y hk hy l ty
  have hl := (l.range (hk 10).le hK y (fun i => (hy.1 i).le) ty).1
  have hd : l.rate ≤ 2 * q.K := by
    apply le_of_mul_le_mul_right _ hE
    unfold Potential.W at heq
    linarith only [heq,ho,mul_le_mul_of_nonneg_left h₇ (hk 10).le,
      mul_le_mul_of_nonneg_right hK hE.le,mul_le_mul_of_nonneg_left hl hm.le,
      mul_le_mul_of_nonneg_left hp hm.le,mul_le_mul_of_nonneg_left hr hm.le,
      mul_pos hm (hy.1 7),mul_pos hm hE]
  have hδ : l.extra ≤ 2 := (l.extra_le hK).trans ((div_le_iff₀ q.hK).mpr hd)
  have bound {T : Set State} (hT : Core k m E R T) (v) (hv : v ∈ T) :
      -E ≤ l.L v ∧ l.L v ≤ -E + 4.2 * E := by
    have hn := hT.nonneg v hv
    have he' : v 0 + v 1 + v 2 + v 3 + v 5 + v 7 = E := congrFun (hT.totals v hv) 0
    refine ⟨(l.range (hk 10).le hK v hn (hT.totals _ hv)).1,?_⟩
    obtain ⟨_,ha,_,hh,hp',_,ht'⟩ := l.bounds (hk 10).le
    change l.a ≤ Sensor.ratio k at ha
    have hu : (k 10 + l.rate) / q.K - 1 ≤ 2 := (le_max_right _ _).trans hδ
    unfold Potential.L
    change (k 10 + l.rate) / (freeze k y hk hy.1).K - 1 ≤ 2 at hu
    linarith only [hc hT v hv,mul_le_mul_of_nonneg_right ha (add_nonneg (hn 0) (hn 7)),
      mul_le_mul_of_nonneg_right hu (hn 7),he',hn 0,hn 1,hn 2,hn 3,hn 5,
      mul_nonpos_of_nonpos_of_nonneg ht' (hn 2),mul_nonpos_of_nonpos_of_nonneg hp' (hn 3),
      mul_nonpos_of_nonpos_of_nonneg (hh.trans hp') (hn 5)]
  have pool := pool_core_width k m E R 1 y hk hm.le hE hy ty l
    (by linarith only [hr,hp,hy.1 7,hE]) zero_le_one le_rfl S hS.compact hS.totals
    hS.nonneg (fun hm' => (hm.ne' hm').elim) (by
      intro v h
      obtain ⟨g,hg,hcl,hder⟩ := hS.lift v h
      exact ⟨⟨g,continuous_iff_continuousAt.mpr fun s => (hder s).continuousAt⟩,hg,hcl,
        fun s => hasDerivAt_pi.mp (hder s)⟩) _ _ (bound hstat y rfl) (bound hS) x hx
  linarith only [(abs_le.mp pool.2.2).1,ht,he,hr,hp,hE,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]

open Copy Copy.Center

/-- At low output, substantial removal relative to growth forces
the undiluted set point to lie below twice the free output. -/
theorem narrow_floor (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (ho : 0.25 * m * R ≤ k 10 * y 7)
    (hy' : y 6 ≤ 1.2 * E) {x : State} (hx : x ∈ S)
    (hc : Sensor.ratio k * (x 0 + x 7) ≤ 1.2 * E) :
    0.5 * y 4 ≤ x 4 := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  obtain ⟨hα,hτ,hβ,hkβ⟩ := coeff hk
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hβ' : (k 9 + k 10) * β k = k 10 :=
    mul_div_cancel₀ _ (add_pos (hk 9) (hk 10)).ne'
  have hu : D k y ≤ 2.2 * E := by
    unfold D Cut.total H A Z T
    linarith only [he,hy',hy.1 0,hy.1 1,mul_pos hτ (hy.1 2),
      mul_pos hα (add_pos (hy.1 0) (hy.1 7)),mul_pos hβ (hy.1 7)]
  have ha : k 0 * Sensor.ratio k ≤ k 8 * β k * (2 * y 6) := by
    have hd := potential_drift hk m E R y
    rw [show velocity k m E R y = 0 from funext hy.2,
      show D k 0 = 0 by simp [D,Cut.total,H,A,Z,T]] at hd
    apply le_of_mul_le_mul_right _ (hy.1 0)
    linarith only [hd,ho,congrArg (fun t => t * y 7) hβ',congrArg (fun t => β k * t) h₇,
      mul_pos (mul_pos hβ hm) (hy.1 7),mul_le_mul_of_nonneg_left hu hm.le,
      mul_le_mul_of_nonneg_left hr hm.le,mul_pos hm hE]
  obtain ⟨v,hv,hl,hs⟩ := peak_linear hS hx (D k)
    (by unfold D Cut.total H A Z T; fun_prop) (fun _ _ h => (derivatives k h).1)
  have hn := hS.nonneg v hv
  have hv' : D k v ≤ 3.4 * E := by
    rcases le_total (v 6) (2 * y 6) with hi|hi
    · have he' : v 0 + v 1 + v 2 + v 3 + v 5 + v 7 = E := congrFun (hS.totals v hv) 0
      unfold D Cut.total H A Z T
      linarith only [hi,hy',he',hn 0,hn 1,mul_nonneg hτ.le (hn 2),
        mul_nonneg hα.le (add_nonneg (hn 0) (hn 7)),mul_nonneg hβ.le (hn 7)]
    rw [potential_drift hk] at hs
    apply le_of_mul_le_mul_left _ hm
    linarith only [hs,mul_pos hm hE,mul_le_mul_of_nonneg_right
      (ha.trans (mul_le_mul_of_nonneg_left hi hkβ.le)) (hn 0)]
  have hnx := hS.nonneg x hx
  have he' : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have ht' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hb : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr
    (le_add_of_nonneg_left (hk 9).le)
  have hτ' : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr
    (le_add_of_nonneg_right (hk 4).le)
  have hi := hl.trans hv'
  unfold D Cut.total H A Z T at hi
  linarith only [hi,hc,he',ht',ht,hr,hE,hnx 0,hnx 1,hnx 2,hnx 3,hnx 5,
    hy.1 5,hy.1 6,hy.1 7,mul_le_mul_of_nonneg_right hb (hnx 7),
    mul_le_mul_of_nonneg_right hτ' (hnx 2)]

/-- With modest catalytic flux the one-sided comparison alone suffices. -/
theorem modest_floor (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hh : 60 * (y 7 + 2 * (y 3 + y 5)) ≤ y 1 + y 2)
    (ho : k 10 * y 7 ≤ 0.25 * m * R) {x : State} (hx : x ∈ S) :
    0.5 * y 4 ≤ x 4 := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₃ h₅
  have hf : k 4 * y 2 = m * (y 6 + y 7 + (y 3 + y 5)) + k 10 * y 7 := by
    linarith only [h₃,h₅,GrowingPair.flux hy]
  have hi : recycle k y * (y 0 + y 1 + y 2) = k 4 * y 2 :=
    div_mul_cancel₀ _ (add_pos (add_pos (hy.1 0) (hy.1 1)) (hy.1 2)).ne'
  have hb : 60 * y 7 ≤ y 0 + y 1 + y 2 := by
    linarith only [hh,hy.1 0,hy.1 3,hy.1 5]
  have hu : y 3 + y 5 ≤ E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 7]
  have hl : 0.65 * R ≤ y 4 := by linarith only [ht,hp,hu,hr,hE,hy.1 3]
  have hw := mul_le_mul_of_nonneg_left (recycle_floor hk hm hy hS hx) hm.le
  rw [← mul_assoc,mul_div_cancel₀ _ hm.ne'] at hw
  apply le_of_mul_le_mul_left _ hm
  linarith only [hw,hf,hi,ho,mul_le_mul_of_nonneg_left hb (recycle_pos hk hy).le,
    mul_le_mul_of_nonneg_left hl hm.le,mul_le_mul_of_nonneg_left hu hm.le,
    mul_le_mul_of_nonneg_left hp hm.le,mul_le_mul_of_nonneg_left hr hm.le,mul_pos hm hE]

end LeanTheory.CRN.Design.Critical.Driven

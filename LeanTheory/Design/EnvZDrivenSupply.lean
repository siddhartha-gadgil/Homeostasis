/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenResidence

/-! # Separate bounds for donor and ADP displacements -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- Separate the stock error from the donor cost in the output estimate. -/
theorem supply_input (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) {B : ℝ} (hx : M 0 ≤ B) {W : ℝ} (hu : M 3 ≤ W)
    (hB : M 6 ≤ B) {T : ℝ} (ht : k 4 * M 2 ≤ T)
    {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1) (he : β * (k 9 + k 10) = k 10) :
    let b := β * k 8 * y 0
    (m + b) * M 4 ≤
      T + 2 * β * k 8 * R * B + (m + 2 * b) * (W + B) := by
  intro b
  have hb₀ : 0 < b := mul_pos (mul_pos hb (hk 8)) (hy.1 0)
  let L := fun x => obs y 3 x + obs y 4 x - β * obs y 6 x
  obtain ⟨z,hz,hez⟩ := (h 4).attained
  have hc : Continuous L := ((Filters.cont y 3).add (Filters.cont y 4)).sub
    (continuous_const.mul (Filters.cont y 6))
  obtain ⟨V,hv⟩ := peak hS.compact ⟨z,hz⟩ hc.continuousOn
  have hl : M 4 ≤ V + (W + B) := by
    have hvz := abs_le.mp (hv.bound z hz)
    unfold L at hvz
    rw [← hez,abs_le]
    have hd := abs_le.mp ((h 6).bound z hz)
    constructor <;> linarith only [hvz.1,hvz.2,(abs_le.mp ((h 3).bound z hz)).1,
      (abs_le.mp ((h 3).bound z hz)).2,hu,hB,mul_le_mul_of_nonneg_left hd.1 hb.le,
      mul_le_mul_of_nonneg_left hd.2 hb.le,mul_le_mul_of_nonneg_right hb' (h 6).pos]
  obtain ⟨x,hx',hev⟩ := hv.attained
  obtain ⟨g,hg,hc',hd⟩ := hS.lift x hx'
  have dh := hd 0
  rw [hg] at dh
  have hs := stationary (u := L) (du := fun v => Filters.speed k m E R 3 v +
      Filters.speed k m E R 4 v - β * Filters.speed k m E R 6 v)
    hx' (fun v hv' => (hv.bound v hv').trans hev.ge) g hg hc'
    (((Filters.derivative y 3 dh).add (Filters.derivative y 4 dh)).sub
      ((Filters.derivative y 6 dh).const_mul β))
  simp only [equation hm hy hS x hx'] at hs
  norm_num [rhs] at hs
  have hi : (m + b) * L x = k 4 * obs y 2 x -
      β * k 8 * x 6 * (obs y 0 x - obs y 6 x) +
      b * (obs y 3 x + (1 - β) * obs y 6 x) := by
    unfold b L
    linarith only [hs,congrArg (fun t => t * obs y 6 x) he]
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx') 1
  have hyx : x 6 ≤ R := by
    linarith only [hr,hS.nonneg x hx' 4,hS.nonneg x hx' 5,hS.nonneg x hx' 7]
  have h₀ := (abs_sub _ _).trans (add_le_add ((h 0).bound x hx') ((h 6).bound x hx'))
  have h₃ := (abs_add_le (obs y 3 x) ((1 - β) * obs y 6 x))
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hb')] at h₃
  have hj : |obs y 3 x + (1 - β) * obs y 6 x| ≤ (W + B) := by
    linarith only [h₃,(h 3).bound x hx',hu,hB,(h 6).bound x hx',mul_nonneg hb.le
      (abs_nonneg (obs y 6 x))]
  have hp := mul_nonneg (mul_pos hb (hk 8)).le (hS.nonneg x hx' 6)
  have hh := (congrArg abs hi).le.trans ((abs_add_le _ _).trans
    (add_le_add (abs_sub _ _) le_rfl))
  rw [abs_mul,abs_of_pos (add_pos hm hb₀),hev,abs_mul,abs_of_pos (hk 4),
    abs_mul (β * k 8 * x 6),abs_of_nonneg hp,abs_mul b,abs_of_pos hb₀] at hh
  linarith only [hh,ht,mul_le_mul_of_nonneg_left hl (add_pos hm hb₀).le,
    mul_le_mul_of_nonneg_left ((h 2).bound x hx') (hk 4).le,
    mul_le_mul_of_nonneg_left (h₀.trans (add_le_add hx hB)) hp,
    mul_le_mul_of_nonneg_right hyx (mul_nonneg (mul_pos hb (hk 8)).le ((h 6).pos.trans hB)),
    mul_le_mul_of_nonneg_left hj hb₀.le]

/-- A relative ADP estimate using free EnvZ as the reference pool. -/
theorem supply_return (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : R ≤ 1.43 * y 4)
    (hq' : 20 * (y 3 + y 5) ≤ y 1 + y 2)
    (hha : y 7 ≤ 0.04 * y 0)
    (hd : 1000 * (y 3 + y 5) ≤ y 4)
    (hmin : ∀ {S : Set State}, Core k m E R S → ∀ x ∈ S, 0.42 * y 4 ≤ x 4)
    {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1) (he : β * (k 9 + k 10) = k 10)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hρd : ρ * (k 0 + m) ≤ k 3 + k 4 + m)
    (hz : 99 * (y 3 + y 5) ≤ y 1 + ρ * y 2)
    (haS : y 0 ≤ 2 * (y 1 + y 2)) (ho : y 7 ≤ 0.018 * y 0)
    (hkR : 4 * k 8 * R * (0.04 * y 0) ≤ (k 9 + k 10 + m) * y 7)
    (hs : 2.1 * (0.10 * (k 4 * y 2) + 2 * β * k 8 * R * (0.04 * y 0) +
      (m + 2 * (β * k 8 * y 0)) * (y 3 + y 5 + 0.04 * y 0)) < (m + β * k 8 * y 0) * (y 6 + y 7)) :
    Global k m E R := by
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hK := add_pos (add_pos (hk 9) (hk 10)) hm
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ w hw
  obtain ⟨M,h⟩ := peaks_exist hS ⟨w,hw⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨w,hw⟩ y
  have hh : U 6 = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (hu 6).pos (Ne.symm hn)
    let P := y 6 + y 7
    let L := 0.04 * y 0
    let B := max (U 6 / y 7) (2.1 * U 4 / P)
    have hP : 0 < P := add_pos (hy.1 6) (hy.1 7)
    have hB : U 6 ≤ y 7 * B := by
      rw [mul_comm,← div_le_iff₀ (hy.1 7)]
      exact le_max_left _ _
    have hB' : 0 < B := (div_pos hp (hy.1 7)).trans_le (le_max_left _ _)
    have h₄ : 2.1 * U 4 ≤ P * B := by
      rw [mul_comm P,← div_le_iff₀ hP]
      exact le_max_right _ _
    obtain ⟨_,hD,_⟩ := relative_stock hk hm hy hS hu hr hq' hha hd (hmin hS) hB h₄
    have hX : U 0 ≤ L * B := residence_gain hk hm hy hS hu hρ hρ' hρd hz ho hB' hB hD
    have hW : U 0 + U 3 ≤ 0.10 * (y 1 + y 2) * B := by
      unfold L at hX
      have hj : 0.04 * y 0 + (y 3 + y 5) ≤ 0.10 * (y 1 + y 2) := by
        linarith only [hz,haS,hy.1 1,hy.1 2,mul_le_mul_of_nonneg_right hρ' (hy.1 2).le]
      linarith only [hX,hD,mul_le_mul_of_nonneg_right hj hB'.le]
    have h₁ : U 6 ≤ L * B := hB.trans (mul_le_mul_of_nonneg_right hha hB'.le)
    have ht₀ : k 4 * U 2 ≤ 0.10 * (k 4 * y 2) * B := by
      have ha := mul_le_mul_of_nonneg_left (nucleotide_atp hk hm hy hS hu) (hk 4).le
      rw [← mul_assoc,← mul_div_assoc,← cycle_balance hk hm hy,
        mul_div_cancel_right₀ _ (add_pos (hy.1 1) (hy.1 2)).ne'] at ha
      linarith only [ha,mul_le_mul_of_nonneg_left hW (cycle_positive hk hm).le,
        congrArg (fun t => t * B) (cycle_balance hk hm hy)]
    have hV := supply_input hk hm hy hS hu hX hD h₁ ht₀ hb hb' he
    have hl : 2.1 * U 4 < P * B := by
      apply lt_of_mul_lt_mul_left _ (add_pos hm (mul_pos (mul_pos hb (hk 8)) (hy.1 0))).le
      unfold P
      unfold L at hV
      linarith only [hV,mul_lt_mul_of_pos_right hs hB']
    have hEq : U 6 = y 7 * B := by
      have hlt : 2.1 * U 4 / P < B := (div_lt_iff₀ hP).mpr (by rw [mul_comm B]; exact hl)
      have eq : B = U 6 / y 7 :=
        le_antisymm (le_of_not_gt fun hgt => (lt_irrefl B) (max_lt hgt hlt)) (le_max_left _ _)
      rw [eq,mul_div_cancel₀ _ (hy.1 7).ne']
    obtain ⟨x,hx,u,hb₀,hi,heq⟩ := oriented hm hy hS hu 6
    norm_num [rhs,hi] at heq
    have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    have hxr : x 6 ≤ R := by linarith only [ht,hS.nonneg x hx 4,hS.nonneg x hx 5,hS.nonneg x hx 7]
    have hL : 0 < L := by unfold L; have := hy.1 0; positivity
    have hb₁ : k 8 * x 6 * (u 0 - U 6) ≤ k 8 * R * (L * B) := by
      apply mul_le_mul_of_nonneg_left (show u 0 - U 6 ≤ L * B by
        linarith only [hp,((hb₀ 0).2.trans hX : u 0 ≤ L * B)]) (mul_nonneg (hk 8).le
          (hS.nonneg x hx 6)) |>.trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxr (hk 8).le)
        (mul_pos hL hB').le
    rw [hEq] at heq hb₁
    change 4 * k 8 * R * L ≤ _ at hkR
    have hl : 2 * U 4 < P * B := by linarith only [hl,(hu 4).pos]
    unfold P at hl
    linarith only [heq,hb₁,congrArg (fun t => t * B) h₇,
      mul_le_mul_of_nonneg_right hkR hB'.le,mul_pos (mul_pos hK (hy.1 7)) hB',
      mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left (hb₀ 4).2
        (by norm_num : (0:ℝ) ≤ 2)).trans_lt hl) (mul_pos (hk 8) (hy.1 0)),
      mul_pos (mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 7)) hB']
  have hz : M 5 = 0 := by
    obtain ⟨x,hx,he⟩ := (h 5).attained
    exact le_antisymm (he.ge.trans (((hu 6).bound x hx).trans_eq hh)) (h 5).pos
  obtain ⟨ha,hz',ht,hv,hd⟩ := comparison hk hm hy hS h (recycle_bounds hk hm hy)
  rw [hz,mul_zero] at ha hz' ht hv hd
  apply recover hk hm hy hS hw
  intro i
  apply abs_nonpos_iff.mp
  apply ((h i).bound w hw).trans
  fin_cases i <;> norm_num <;> first | assumption | exact hz.le


/-- A donor comparison with free sensor permits either nucleotide ordering. -/
theorem supply_ceiling (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hh : 7 * R * y 7 ≤ y 0 * y 6) (hl : y 7 ≤ 0.018 * y 0)
    (hu : 99 * (y 3 + y 5) ≤ y 1 + y 2) {x : State} (hx : x ∈ S) :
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
    have hi : k 1 * y 1 ≤ 1.018 * (k 0 + m) * y 0 := by
      linarith only [h₀,h₇,mul_le_mul_of_nonneg_left hl hm.le,mul_pos (hk 0) (hy.1 0)]
    have ht : k 1 * d * (y 1 + y 2) = (k 2 + d) * (k 1 * y 1) := by
      unfold d
      linarith only [congrArg (fun t => k 1 * t) h₂]
    have hb : E ≤ 1.02 * (y 1 + y 2) + 1.2 * y 0 := by
      linarith only [he,hl,hu,hy.1 0,hy.1 1,hy.1 2]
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

/-- Credit any fraction of the ATP pool allowed by the exit rates. -/
theorem residence_partition (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hlow : 0.24 * R ≤ y 6 + y 7)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hρd : ρ * (k 0 + m) ≤ k 3 + k 4 + m)
    (hz₀ : 99 * (y 3 + y 5) ≤ y 1 + ρ * y 2) (ho₀ : y 7 ≤ 0.018 * y 0) :
    Global k m E R := by
  have hfz : 99 * (y 3 + y 5) ≤ y 1 + y 2 := by
    linarith only [hz₀,mul_le_mul_of_nonneg_right hρ' (hy.1 2).le]
  have hR : 0 < R := by linarith only [hr,hE]
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hd : y 3 + y 5 ≤ 0.01 * E := by
    linarith only [hfz,he,hy.1 2,hy.1 0,hy.1 7]
  have hh : 20 * (y 3 + y 5) ≤ y 1 + y 2 := by
    linarith only [hfz,hy.1 3,hy.1 5,hy.1 2]
  rcases le_total (2 * (y 1 + y 2)) (y 0) with haS|haS
  · apply cascade_global hk hm hE hy hr hp hh
    have hsmall : y 7 + 2 * (y 3 + y 5) ≤ 0.03 * y 0 := by
      linarith only [ho₀,hfz,haS,hy.1 2,hy.1 0]
    linarith only [mul_le_mul_of_nonneg_left hsmall hR.le,
      mul_le_mul_of_nonneg_left hlow (hy.1 0).le]
  have hl : y 7 ≤ 0.04 * y 0 := by linarith only [ho₀,hy.1 0]
  have hy6 : 0.23 * R ≤ y 6 := by
    linarith only [hr,he,ho₀,hlow,hE,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5]
  have hi : 7 * R * y 7 ≤ y 0 * y 6 := by
    linarith only [mul_le_mul_of_nonneg_left ho₀ hR.le,
      mul_le_mul_of_nonneg_left hy6 (hy.1 0).le,mul_pos hR (hy.1 0)]
  have hmin : ∀ {S : Set State}, Core k m E R S → ∀ x ∈ S, 0.42 * y 4 ≤ x 4 := by
    intro S hS x hz
    have relax (ht : 0.5 * y 4 ≤ x 4) : 0.42 * y 4 ≤ x 4 := by linarith only [ht,hy.1 4]
    rcases le_total (k 10 * y 7) (0.25 * m * R) with ho|ho
    · exact relax <| modest_floor hk hm hE hy hS hr hp
        (by linarith only [hl,hy.1 1,hy.1 2,hy.1 7]) ho hz
    rcases le_total (k 0) (k 3 + k 4) with ha|ha
    swap
    · have hs {T : Set State} (hT : Core k m E R T) (v) (hv : v ∈ T) :
          Sensor.ratio k * (v 0 + v 7) ≤ 1.2 * E :=
        (supply_ceiling hk hm hy hT hi ho₀ hfz hv).2 ha
      exact relax <| wide_floor hk hm hE hy hS hr hp ho hs
        (by linarith only [hy6,hr,hE]) hz
    have hs (v) (hv : v ∈ S) : v 0 + v 7 ≤ 1.2 * y 0 :=
      (supply_ceiling hk hm hy hS hi ho₀ hfz hv).1 ha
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
    have hfloor (v) (hv : v ∈ S) : 0.616 * y 0 ≤ v 0 := by
      have hb := complex_ceiling hk hm hy hS hi hs hv
      linarith only [hb,(hstock v hv).1]
    have hsmall : 100 * (y 3 + y 5) ≤ y 6 + y 7 := by
      linarith only [hd,hlow,hr,hE,hy.1 0,hy.1 7]
    exact twin_floor hk hm hE hy hS hr hp hsmall hfloor (fun v hv => (hstock v hv).2) hz
  let β := k 10 / (k 9 + k 10)
  have hK := add_pos (hk 9) (hk 10)
  have hb : 0 < β := div_pos (hk 10) hK
  have hb' : β ≤ 1 := (div_le_one hK).mpr (by linarith only [hk 9])
  have hβ : β * (k 9 + k 10) = k 10 := div_mul_cancel₀ _ hK.ne'
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₇ := hy.2 7
  norm_num [envz_field] at h₃ h₅ h₇
  have hf : k 4 * y 2 = m * (y 6 + y 7 + y 3 + y 5) + k 10 * y 7 := by
    linarith only [h₃,h₅,GrowingPair.flux hy]
  refine supply_return hk hm hE hR hy ?_ hh hl ?_ hmin hb hb' hβ hρ hρ' hρd hz₀ haS ho₀ ?_ ?_
  · linarith only [hr,hr',hp,hd,hE,hy.1 0,hy.1 3,hy.1 7]
  · linarith only [hr,hr',hp,hd,hE,hy.1 0,hy.1 3,hy.1 7]
  · linarith only [h₇,mul_le_mul_of_nonneg_left hy6 (mul_pos (hk 8) (hy.1 0)).le,
      mul_pos (mul_pos (hk 8) (hy.1 0)) hR]
  have hb₀ := mul_pos (mul_pos hb (hk 8)) (hy.1 0)
  have hcost : y 3 + y 5 + 0.04 * y 0 ≤ 0.002 * R := by
    linarith only [hr,hd,he,hy.1 7,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hE]
  have hcat : k 10 * y 7 ≤ β * k 8 * y 0 * y 6 := by
    linarith only [congrArg (fun t => β * t) h₇,congrArg (fun t => t * y 7) hβ,
      mul_pos (mul_pos hb hm) (hy.1 7)]
  linarith only [hf,hcat,mul_le_mul_of_nonneg_left hcost hm.le,
    mul_le_mul_of_nonneg_left hd hm.le,mul_le_mul_of_nonneg_left hr hm.le,
    mul_le_mul_of_nonneg_left hcost hb₀.le,mul_le_mul_of_nonneg_left hlow hb₀.le,
    mul_le_mul_of_nonneg_left hlow hm.le,mul_pos hb₀ (hy.1 7),
    mul_pos hm hR,mul_pos hb₀ hR,mul_pos hm (hy.1 0),mul_pos hb₀ (hy.1 0)]

/-- No bound on the ATP-bound fraction or on free ADP occupancy. -/
theorem supply_partition (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hlow : 0.24 * R ≤ y 6 + y 7)
    (hfz : 99 * (y 3 + y 5) ≤ y 1) (ho₀ : y 7 ≤ 0.018 * y 0) :
    Global k m E R := by
  apply residence_partition hk hm hE hy hr hp hlow (ρ := 0) le_rfl zero_le_one _ _ ho₀
  · rw [zero_mul]
    exact (add_pos (add_pos (hk 3) (hk 4)) hm).le
  · simpa using hfz

/-- The entire ATP-bound pool counts for slow ADP release. -/
theorem residence_slow (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hlow : 0.24 * R ≤ y 6 + y 7)
    (ha : k 0 ≤ k 3 + k 4)
    (hfz : 99 * (y 3 + y 5) ≤ y 1 + y 2) (ho₀ : y 7 ≤ 0.018 * y 0) :
    Global k m E R := by
  exact residence_partition hk hm hE hy hr hp hlow zero_le_one le_rfl
    (by linarith only [ha]) (by simpa using hfz) ho₀

/-- Global stability for a predominantly free sensor with a small
removal complex relative to ADP-bound sensor. -/
theorem supply_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hlow : 0.24 * R ≤ y 6 + y 7)
    (hfz : 0.99 * E ≤ y 1) (ho₀ : y 7 ≤ 0.018 * y 0) :
    Global k m E R := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  exact supply_partition hk hm hE hy hr hp hlow
    (by linarith only [he,hfz,hy.1 0,hy.1 2,hy.1 7]) ho₀

end LeanTheory.CRN.Design.Critical.Driven

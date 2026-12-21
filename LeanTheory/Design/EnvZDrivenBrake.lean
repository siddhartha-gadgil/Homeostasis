/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenFluxPoolsFamily

/-! # Damping by catalytic removal in a compensated phosphate balance -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- A weighted average of the donor and complex errors controls the ADP stock. -/
theorem brake_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) (ha : k 0 ≤ k 3 + k 4)
    (hr : R ≤ 1.5 * y 4)
    (hg : 4 * ((y 3 + y 5) / (y 1 + y 2)) +
      2 * ((y 3 + y 5) * ((recycle k y + k 10) / m) / y 4) ≤ 0.6)
    (hf : (recycle k y + k 10) / m * y 7 ≤ 0.5 * y 4) :
    M 0 ≤ M 6 ∧ M 3 ≤ M 6 := by
  have hu (hx : M 6 < M 0) : M 0 < M 3 := by
    apply lt_of_mul_lt_mul_left _ (mul_pos (hk 1) (hy.1 1)).le
    have hs := add_pos (hy.1 1) (hy.1 2)
    linarith only [nucleotide_full hk hm hy hS h ha,
      mul_lt_mul_of_pos_left hx (mul_pos hs (hk 0)),
      mul_nonneg (mul_pos hs hm).le (h 0).pos]
  let w := (recycle k y + k 10) / m
  let V := min (w * M 6) (0.5 * y 4)
  let D := y 3 + y 5
  let q := D / (y 1 + y 2)
  have hw : 0 < w := div_pos (add_pos (recycle_pos hk hy) (hk 10)) hm
  have hD : 0 < D := add_pos (hy.1 3) (hy.1 5)
  have hq : 0 < q := div_pos hD (add_pos (hy.1 1) (hy.1 2))
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hmin (x) (hx : x ∈ S) : 0.5 * y 4 ≤ x 4 := by
    linarith only [ht,hr,hf,recycle_floor hk hm hy hS hx,hy.1 5]
  have hv (x) (hx : x ∈ S) : |x 4 - y 4| ≤ V := by
    have ht' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    refine le_min (recycle_input hk hm hy hS h x hx) (abs_le.mpr ?_)
    constructor <;> linarith only [ht',hr,hmin x hx,hS.nonneg x hx 5,hS.nonneg x hx 6,
      hS.nonneg x hx 7]
  have hv₀ : 0 ≤ V := le_min (mul_nonneg hw.le (h 6).pos)
    (mul_nonneg (by norm_num) (hy.1 4).le)
  let P := 2 * D + 2 * q * (M 0 + M 3)
  have hp : 0 ≤ P := by
    have := (h 0).pos
    have := (h 3).pos
    unfold P
    positivity
  have hP (x) (hx : x ∈ S) : x 3 ≤ P := donor_deviation hk hm hy hS h hmin hx
  have hi := (bounded_split hk hm hy hS h hp hP hv₀ hv).2
  have hb : P * V / y 4 ≤ 2 * (D * w / y 4) * M 6 + q * (M 0 + M 3) := by
    rw [div_le_iff₀ (hy.1 4)]
    have he := div_mul_cancel₀ (D * w) (hy.1 4).ne'
    have v₁ : V ≤ w * M 6 := min_le_left _ _
    have v₂ : V ≤ 0.5 * y 4 := min_le_right _ _
    unfold P
    linarith only [congrArg (fun t => t * M 6) he,mul_le_mul_of_nonneg_left v₁ hD.le,
      mul_le_mul_of_nonneg_left v₂ (mul_nonneg hq.le (add_nonneg (h 0).pos (h 3).pos))]
  change 4 * q + 2 * (D * w / y 4) ≤ 0.6 at hg
  change 3 * M 3 ≤ 5 * (q * (M 0 + M 3) + P * V / y 4) at hi
  have hy' : M 3 ≤ M 6 := by
    by_contra! ht'
    have hx : M 0 ≤ M 3 := by
      rcases le_or_gt (M 0) (M 6) with h₀|h₀
      · exact h₀.trans ht'.le
      exact (hu h₀).le
    linarith only [hi,hb,mul_le_mul_of_nonneg_right hg (h 3).pos,
      mul_le_mul_of_nonneg_left hx hq.le,mul_lt_mul_of_pos_left ht'
        (div_pos (mul_pos hD hw) (hy.1 4))]
  exact ⟨le_of_not_gt fun hn => (not_lt_of_ge hy') (hn.trans (hu hn)),hy'⟩

/-- Subtract the fraction of bound phosphate destined for catalytic loss.
This retains a positive damping coefficient even at low dilution. -/
theorem brake_input (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) {B : ℝ} (hx : M 0 ≤ B) (hu : M 3 ≤ B)
    (hB : M 6 ≤ B) {T : ℝ} (ht : k 4 * M 2 ≤ T)
    {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1) (he : β * (k 9 + k 10) = k 10) :
    let b := β * k 8 * y 0
    (m + b) * M 4 ≤
      T + (2 * β * k 8 * R + 2 * m + 4 * b) * B := by
  intro b
  have hb₀ : 0 < b := mul_pos (mul_pos hb (hk 8)) (hy.1 0)
  let L := fun x => obs y 3 x + obs y 4 x - β * obs y 6 x
  obtain ⟨z,hz,hez⟩ := (h 4).attained
  have hc : Continuous L := ((Filters.cont y 3).add (Filters.cont y 4)).sub
    (continuous_const.mul (Filters.cont y 6))
  obtain ⟨V,hv⟩ := peak hS.compact ⟨z,hz⟩ hc.continuousOn
  have hl : M 4 ≤ V + 2 * B := by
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
  have hj : |obs y 3 x + (1 - β) * obs y 6 x| ≤ 2 * B := by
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

/-- A common radius also controls ATP input. -/
theorem brake_radius (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) {B : ℝ} (hx : M 0 ≤ B) (hu : M 3 ≤ B)
    (hB : M 6 ≤ B)
    {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1) (he : β * (k 9 + k 10) = k 10) :
    let b := β * k 8 * y 0
    (m + b) * M 4 ≤
      (2 * cycleRate k m + 2 * β * k 8 * R + 2 * m + 4 * b) * B := by
  have ht : k 4 * M 2 ≤ 2 * cycleRate k m * B := by
    have ha := mul_le_mul_of_nonneg_left (nucleotide_atp hk hm hy hS h) (hk 4).le
    rw [← mul_assoc,← mul_div_assoc,← cycle_balance hk hm hy,
      mul_div_cancel_right₀ _ (add_pos (hy.1 1) (hy.1 2)).ne'] at ha
    linarith only [ha,mul_le_mul_of_nonneg_left (add_le_add hx hu) (cycle_positive hk hm).le]
  intro b
  have hi := brake_input hk hm hy hS h hx hu hB ht hb hb' he
  dsimp only at hi
  unfold b
  linarith only [hi]

/-- Specialize to the peak error of the removal complex. -/
theorem brake_output (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) (hx : M 0 ≤ M 6) (hu : M 3 ≤ M 6)
    {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1) (he : β * (k 9 + k 10) = k 10) :
    let b := β * k 8 * y 0
    (m + b) * M 4 ≤
      (2 * cycleRate k m + 2 * β * k 8 * R + 2 * m + 4 * b) * M 6 := by
  exact brake_radius hk hm hy hS h hx hu le_rfl hb hb' he

/-- Convergence using catalytic damping. -/
theorem brake_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (ha : k 0 ≤ k 3 + k 4)
    (hr : R ≤ 1.5 * y 4)
    (hg : 4 * ((y 3 + y 5) / (y 1 + y 2)) +
      2 * ((y 3 + y 5) * ((recycle k y + k 10) / m) / y 4) ≤ 0.6)
    (hf : (recycle k y + k 10) / m * y 7 ≤ 0.5 * y 4)
    {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1) (he : β * (k 9 + k 10) = k 10)
    (hs : (2 * cycleRate k m + 2 * β * k 8 * R + 2 * m + 4 * (β * k 8 * y 0)) * y 7 <
      (m + β * k 8 * y 0) * (y 6 + y 7)) :
    Global k m E R := by
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hK := add_pos (add_pos (hk 9) (hk 10)) hm
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ w hw
  obtain ⟨M,h⟩ := peaks_exist hS ⟨w,hw⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨w,hw⟩ y
  obtain ⟨hX,hD⟩ := brake_stock hk hm hy hS hu ha hr hg hf
  have hV := brake_output hk hm hy hS hu hX hD hb hb' he
  have hh : U 6 = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (hu 6).pos (Ne.symm hn)
    obtain ⟨x,hx,u,hb₀,hi,heq⟩ := oriented hm hy hS hu 6
    norm_num [rhs,hi] at heq
    have hlow : (y 6 + y 7) * U 6 ≤ y 7 * U 4 := by
      apply le_of_mul_le_mul_left _ hK
      linarith only [congrArg (fun t => t * y 6) heq,
        congrArg (fun t => (U 4 - U 6) * t) h₇,
        mul_le_mul_of_nonneg_left ((hb₀ 0).2.trans hX)
          (mul_nonneg (mul_nonneg (hk 8).le (hS.nonneg x hx 6)) (hy.1 6).le),
        mul_le_mul_of_nonneg_left (hb₀ 4).2 (mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 6)).le]
    linarith only [mul_le_mul_of_nonneg_left hlow
      (add_pos hm (mul_pos (mul_pos hb (hk 8)) (hy.1 0))).le,
      mul_le_mul_of_nonneg_right hV (hy.1 7).le,mul_lt_mul_of_pos_right hs hp]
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

end LeanTheory.CRN.Design.Critical.Driven

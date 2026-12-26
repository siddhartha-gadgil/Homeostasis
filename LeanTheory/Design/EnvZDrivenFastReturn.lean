/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenReturnGlobal

/-! # Resolving fast transfer into two scalar equations -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set Lifted

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}

/-- Select a chemical decay rate at least as large as the equilibrium
transfer gain and absorb the complex coefficient into that decay. -/
theorem fast_weight (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < y 4)
    (hg : k 0 ≤ donorExit k m (y 4)) :
    ∃ p : ℝ, 0 < p ∧ k 0 ≤ p * (k 5 * y 4) ∧
      k 7 = p * (k 5 * y 4 + k 6 + k 7 - p * (k 5 * y 4)) := by
  have ht := mul_pos (hk 5) hr
  obtain ⟨α,β,ha,hb,he,hp⟩ := transfer_roots ht (hk 6) (hk 7)
  have hα : k 0 ≤ α := by
    apply hg.trans
    apply (div_le_iff₀ (add_pos (add_pos (add_pos ht (hk 6)) (hk 7)) hm)).mpr
    linarith only [hp,congrArg (fun t => α*t) he,sq_nonneg α,mul_nonneg ha hm.le]
  refine ⟨α / (k 5 * y 4),div_pos ((hk 0).trans_le hα) ht,?_,?_⟩
  · rwa [div_mul_cancel₀ _ ht.ne']
  rw [div_mul_cancel₀ _ ht.ne',div_mul_eq_mul_div,eq_div_iff ht.ne']
  linarith only [hp,congrArg (fun t => α*t) he]

/-- The nucleotide contrast keeps the factor lost by weighting the donor. -/
theorem BalanceRow.fast_contrast (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak S (obs y i) (U i))
    (ha : k 0 ≤ k 3 + k 4) {b : ℝ}
    (hb : b * (k 3 + k 4 + m) = k 3 + k 4 - k 0)
    (hu₀ : U 0 ≤ D) (hX : D ≤ n * (D - U 6)) :
    ∀ z ∈ S, |γ * obs y 2 z - n * obs y 0 z| ≤ (n - 1 + b) * D := by
  obtain ⟨v,hv,_⟩ := (hu 0).attained
  have hcont : Continuous (contrast k y) :=
    (continuous_const.mul (Filters.cont y 0)).sub (continuous_const.mul (Filters.cont y 2))
  obtain ⟨Z,hz⟩ := peak hS.compact ⟨v,hv⟩ hcont.continuousOn
  obtain ⟨x,hx,he⟩ := hz.attained
  obtain ⟨g,hg,hc,hd⟩ := hS.lift x hx
  have h := hd 0
  rw [hg] at h
  have hs := stationary (u := contrast k y)
    (du := fun z => k 2 * Filters.speed k m E R 0 z - k 1 * Filters.speed k m E R 2 z)
    hx (fun z hz' => (hz.bound z hz').trans he.ge) g hg hc
    (((Filters.derivative y 0 h).const_mul (k 2)).sub ((Filters.derivative y 2 h).const_mul (k 1)))
  rw [equation hm hy hS x hx,equation hm hy hS x hx] at hs
  norm_num [rhs] at hs
  have hd' := add_pos (hk 3) (hk 4)
  have h₆ := mul_le_mul_of_nonneg_left ((hu 6).bound x hx) (mul_pos (hk 0) (hk 2)).le
  have hid : (m + (k 3 + k 4)) * contrast k y x =
      k 2 * (k 3 + k 4 - k 0) * obs y 0 x + k 0 * k 2 * obs y 6 x := by
    unfold contrast
    linarith only [hs]
  have ht := congrArg abs hid
  rw [abs_mul,abs_of_pos (add_pos hm hd'),he] at ht
  have hq := mul_nonneg (hk 2).le (sub_nonneg.mpr ha)
  have hh := ht.le.trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg hq,abs_mul (k 0 * k 2),abs_of_pos (mul_pos (hk 0) (hk 2))] at hh
  have hz' : n * Z ≤ k 2 * ((n - 1 + b) * D) := by
    apply le_of_mul_le_mul_left _ (add_pos hm hd')
    have hj : (m + (k 3 + k 4)) * Z ≤ k 2 * (k 3 + k 4 - k 0) * D +
        k 0 * k 2 * U 6 := by
      linarith only [hh,h₆,mul_le_mul_of_nonneg_left (((hu 0).bound x hx).trans hu₀) hq]
    linarith only [mul_le_mul_of_nonneg_left hj q.hn₀.le,
      mul_le_mul_of_nonneg_left hX (mul_pos (hk 2) (add_pos (hk 0) hm)).le,
      congrArg (fun t => t * k 2 * D) hb,
      mul_nonneg (mul_pos (mul_pos hm (hk 2)) q.hn₀).le (hu 6).pos]
  intro z hz₀
  apply le_of_mul_le_mul_left _ (hk 2)
  have heq : k 2 * (γ * obs y 2 z - n * obs y 0 z) = -n * contrast k y z := by
    unfold contrast
    linarith only [congrArg (fun t => t * obs y 2 z) q.hn]
  rw [← abs_of_pos (hk 2),← abs_mul,heq,abs_mul,abs_neg,abs_of_pos q.hn₀,abs_of_pos (hk 2)]
  exact (mul_le_mul_of_nonneg_left (hz.bound z hz₀) q.hn₀.le).trans hz'

/-- The untilted reading inherits the common radius. -/
theorem BalanceRow.fast_pair (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hu₀ : M 0 ≤ D) (hX : D ≤ n * (D - M 6)) (hY : M 3 ≤ 2 * D)
    {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b)
    (hbe : b * k 4 = γ * (k 3 + k 4 - k 0))
    (hc : ∀ u ∈ S, |exitRow n γ p b u - exitRow n γ p b y| ≤ (n - 1 + 2 * b) * D)
    {x : State} (hx : x ∈ S) :
    |exitRow n γ 0 b x - exitRow n γ 0 b y| ≤ (n - 1 + 2 * b) * D := by
  obtain ⟨u,hu,hu',hs⟩ := test_linear hS hx y (exitRow n γ 0 b)
    (by unfold exitRow; fun_prop) (by
      intro p v h'
      have hi := hasDerivAt_pi.mp h'
      exact (((hi 2).const_mul γ).sub (((hi 0).add (hi 7)).const_mul n)).add
        ((((hi 3).add (hi 5)).sub ((hi 5).const_mul 0)).const_mul b))
  rw [q.return_drift hy hbe] at hs
  let L := p * (k 0 + m) + k 7
  have hL : 0 < L := add_pos (mul_pos hp (add_pos (hk 0) hm)) (hk 7)
  have he : L * (exitRow n γ 0 b u - exitRow n γ 0 b y) =
      k 7 * (exitRow n γ p b u - exitRow n γ p b y) +
      p * b * k 0 * obs y 3 u - p * n * k 0 * obs y 6 u := by
    norm_num [exitRow,obs,Filters.read,L] at hs ⊢
    linarith only [congrArg (fun t => p*t) hs]
  apply hu'.trans
  apply le_of_mul_le_mul_left _ hL
  rw [← abs_of_pos hL,← abs_mul,he,abs_of_pos hL]
  apply ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
  have hpb := mul_nonneg (mul_nonneg hp.le hb) (hk 0).le
  have hpn := mul_pos (mul_pos hp q.hn₀) (hk 0)
  rw [abs_mul,abs_of_pos (hk 7),abs_mul (p*b*k 0),abs_of_nonneg hpb,
    abs_mul (p*n*k 0),abs_of_pos hpn]
  unfold L
  linarith only [mul_le_mul_of_nonneg_left (hc u hu) (hk 7).le,
    mul_le_mul_of_nonneg_left (((h 3).bound u hu).trans hY) hpb,
    mul_le_mul_of_nonneg_left ((h 6).bound u hu) hpn.le,
    mul_le_mul_of_nonneg_left hX (mul_pos hp (hk 0)).le,
    mul_nonneg (mul_pos hp hm).le (show 0 ≤ (n - 1 + 2 * b) * D by
      linarith only [hX,mul_nonneg hb ((h 0).pos.trans hu₀),mul_nonneg q.hn₀.le (h 6).pos])]

/-- At the selected root the tilted equation has only the
contrast, regulator forcing and removal displacement as inputs. -/
theorem BalanceRow.fast_tilt (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (ha : k 0 ≤ k 3 + k 4) (hu₀ : M 0 ≤ D) (hX : D ≤ n * (D - M 6))
    (hr : ∀ u ∈ S, u 3 * |u 4 - y 4| ≤ y 4 * D)
    {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b)
    (hg : k 0 ≤ p * (k 5 * y 4))
    (hJ : k 7 = p * (k 5 * y 4 + k 6 + k 7 - p * (k 5 * y 4)))
    (hbe : b * k 4 = γ * (k 3 + k 4 - k 0))
    (hbd : b * (k 3 + k 4 + m) = k 3 + k 4 - k 0)
    {x : State} (hx : x ∈ S) :
    |exitRow n γ p b x - exitRow n γ p b y| ≤ (n - 1 + 2 * b) * D := by
  obtain ⟨u,hu,hu',hs⟩ := test_linear hS hx y (exitRow n γ p b)
    (by unfold exitRow; fun_prop) (by
      intro f v h'
      have hi := hasDerivAt_pi.mp h'
      exact (((hi 2).const_mul γ).sub (((hi 0).add (hi 7)).const_mul n)).add
        ((((hi 3).add (hi 5)).sub ((hi 5).const_mul p)).const_mul b))
  rw [q.return_drift hy hbe] at hs
  let r := p * (k 5 * y 4)
  have hr₀ : 0 < r := (hk 0).trans_le hg
  have hr₁ : 0 ≤ r - k 0 := sub_nonneg.mpr hg
  have he : (r + m) * (exitRow n γ p b u - exitRow n γ p b y) =
      (r - k 0) * (γ * obs y 2 u - n * obs y 0 u) -
      b * p * k 5 * u 3 * (u 4 - y 4) - n * k 0 * obs y 6 u := by
    unfold r
    norm_num [exitRow,obs,Filters.read] at hs ⊢
    linarith only [hs,congrArg (fun t => b*(u 5-y 5)*t) hJ]
  apply hu'.trans
  apply le_of_mul_le_mul_left _ (add_pos hr₀ hm)
  have hi := (congrArg abs he).le.trans ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl))
  have ht := mul_nonneg (mul_nonneg hb hp.le) (hk 5).le
  rw [abs_mul,abs_of_pos (add_pos hr₀ hm),abs_mul (r-k 0),abs_of_nonneg hr₁,
    abs_mul (b*p*k 5*u 3),abs_of_nonneg (mul_nonneg ht (hS.nonneg u hu 3)),
    abs_mul (n*k 0),abs_of_pos (mul_pos q.hn₀ (hk 0))] at hi
  have hj : b * p * k 5 * u 3 * |u 4 - y 4| ≤ b * r * D := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_left (hr u hu) ht]
  have hc := q.fast_contrast hk hm hy hS h ha hbd hu₀ hX u hu
  linarith only [hi,hj,mul_le_mul_of_nonneg_left hc hr₁,
    mul_le_mul_of_nonneg_left ((h 6).bound u hu) (mul_pos q.hn₀ (hk 0)).le,
    mul_le_mul_of_nonneg_left hX (hk 0).le,
    mul_nonneg (mul_nonneg (hk 0).le hb) ((h 0).pos.trans hu₀),
    mul_nonneg hm.le (show 0 ≤ (n - 1 + 2 * b) * D by
      linarith only [hX,mul_nonneg hb ((h 0).pos.trans hu₀),mul_nonneg q.hn₀.le (h 6).pos])]

/-- Bound the combined correction without estimating donor and
nucleotide terms separately. -/
theorem BalanceRow.fast_cost (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (ha : k 0 ≤ k 3 + k 4) (hg : k 0 ≤ donorExit k m (y 4))
    (hr : ∀ u ∈ S, u 3 * |u 4 - y 4| ≤ y 4 * D)
    (hY : M 3 ≤ 2 * D) (hu₀ : M 0 ≤ D) (hX : D ≤ n * (D - M 6)) :
    ∀ z ∈ S, |obs y 3 z + (γ * obs y 2 z - n * obs y 0 z)| ≤ (1+n) * D := by
  obtain ⟨p,hp,hg',hJ⟩ := fast_weight hk hm (hy.1 4) hg
  let b := (k 3 + k 4 - k 0) / (k 3 + k 4 + m)
  have hd := add_pos (add_pos (hk 3) (hk 4)) hm
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr ha) hd.le
  have hb' : b ≤ 1 := (div_le_one hd).mpr (by linarith only [hm,hk 0])
  have hbd : b * (k 3 + k 4 + m) = k 3 + k 4 - k 0 := div_mul_cancel₀ _ hd.ne'
  have hbe : b * k 4 = γ * (k 3 + k 4 - k 0) := by
    linarith only [congrArg (fun t => b*t) q.hg,congrArg (fun t => γ*t) hbd]
  intro z hz
  have hw := q.fast_pair hk hm hy hS h hu₀ hX hY hp hb hbe
    (fun _ hu => q.fast_tilt hk hm hy hS h ha hu₀ hX hr hp hb hg' hJ hbe hbd hu) hz
  rw [show obs y 3 z + (γ * obs y 2 z - n * obs y 0 z) =
    exitRow n γ 0 b z - exitRow n γ 0 b y + (1-b)*obs y 3 z by
      norm_num [exitRow,obs,Filters.read]; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hb')]
  linarith only [hw,mul_le_mul_of_nonneg_left (((h 3).bound z hz).trans hY)
    (sub_nonneg.mpr hb')]

/-- A positive stock peak must come from a large removal, donor or
regulator displacement. The conclusion has no upper bound on transfer. -/
theorem BalanceRow.fast_stock (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (ha : k 0 ≤ k 3 + k 4) (hg : k 0 ≤ donorExit k m (y 4))
    (hr : ∀ u ∈ S, u 3 * |u 4 - y 4| ≤ y 4 * M 0)
    (hY : M 3 ≤ 2 * M 0) (hpos : 0 < M 0) :
    n * (M 0 - M 6) < M 0 := by
  by_contra! hX
  have h₀ : M 6 ≤ M 0 := by
    apply le_of_mul_le_mul_left _ q.hn₀
    linarith only [hX,hpos]
  have hc := q.fast_cost hk hm hy hS h ha hg hr hY le_rfl hX
  obtain ⟨x,hx,hx',hs⟩ := at_peak hS (h 0)
  rw [equation hm hy hS x hx] at hs
  norm_num [rhs] at hs
  have hn := q.hn₀
  have hR := q.stock_contrast hk hm hy hS h ha
    (le_refl (n * (M 0 - M 6))) (mul_nonneg hn.le (sub_nonneg.mpr h₀)) x hx
  let L := k 0 + m
  have hL := add_pos (hk 0) hm
  have he : n * (L + k 1 + k 2) * obs y 0 x =
      n * k 0 * obs y 6 x - n * k 1 * (obs y 3 x + (γ * obs y 2 x - n * obs y 0 x))
        - (1-γ) * k 2 * (γ * obs y 2 x - n * obs y 0 x) := by
    unfold L
    linarith only [congrArg (fun t => n*t) hs,
      congrArg (fun t => n * k 1 * t) (conservation hm hy hS hx),
      congrArg (fun t => ((1-γ) * obs y 2 x + n * obs y 0 x) * t) q.hn]
  have hi := (congrArg abs he).le.trans ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl))
  have hK : 0 < L + k 1 + k 2 := add_pos (add_pos hL (hk 1)) (hk 2)
  have hγ := mul_nonneg (sub_nonneg.mpr q.g1) (hk 2).le
  rw [abs_mul,abs_of_pos (mul_pos hn hK),hx',abs_mul (n*k 0),abs_of_pos (mul_pos hn (hk 0)),
    abs_mul (n*k 1),abs_of_pos (mul_pos hn (hk 1)),abs_mul ((1-γ)*k 2),abs_of_nonneg hγ] at hi
  unfold L at hi
  linarith only [hi,mul_le_mul_of_nonneg_left hR hγ,
    mul_le_mul_of_nonneg_left (hc x hx) (mul_pos hn (hk 1)).le,
    mul_le_mul_of_nonneg_left ((h 6).bound x hx) (mul_pos hn (hk 0)).le,
    mul_le_mul_of_nonneg_left h₀ (mul_pos hn (hk 0)).le,
    mul_pos (mul_pos hn hm) hpos,
    mul_nonneg (mul_pos hn (hk 1)).le (h 6).pos,
    congrArg (fun t => n * M 0 * t) q.hn]


end LeanTheory.CRN.Design.Critical.Driven

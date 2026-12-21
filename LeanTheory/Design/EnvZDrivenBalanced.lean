/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenMatchedFamily

/-! # A balance with no free sensor forcing -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set Lifted

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}

variable {s δ : ℝ}

/-- Interpolate the stock and output balances, correcting the complex weight. -/
def balancedRow (n γ θ j l β s δ : ℝ) (x : State) :=
  residual θ j l β x + (1 - s) * mixed n γ θ j l x + (β - δ) * x 7

/-- Match both sensor branches, leaving only substrate errors and dilution. -/
structure BalanceRow (k : Fin 11 → ℝ) (m E : ℝ) (y : State)
    (n γ θ j l w β s δ : ℝ) : Prop extends Mix k m y n γ θ j l w β where
  hn₀ : 0 < n
  hs : 0 ≤ s
  s1 : s ≤ 1
  hd : 0 ≤ δ
  cost : δ * (k 9 + k 10 + m) ≤ k 10 + s * w
  total : s * w * E = m * (y 3 + y 5 + y 6 + y 7)
  drift : ∀ R x, x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E →
    balancedRow n γ θ j l β s δ (velocity k m E R x) =
      s * θ * j * k 5 * x 3 * (x 4 - y 4) - δ * k 8 * x 0 * (x 6 - y 6)
      - m * (x 3 + x 5 + x 6 + x 7 - (y 3 + y 5 + y 6 + y 7))

/-- The exact identity holds at arbitrary positive rates and dilution. -/
theorem balanced_exists (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) :
    ∃ γ θ j l w β s δ, BalanceRow k m E y (loadRatio k m) γ θ j l w β s δ := by
  obtain ⟨γ,θ,j,l,w,β,q⟩ := mixing hk hm hy
  let n := loadRatio k m
  have hn : 0 < n := (load_eq hk hm hy).1
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hE : 0 < E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₃ h₅
  have hf : k 4 * y 2 = m * (y 3 + y 5 + y 6 + y 7) + k 10 * y 7 := by
    linarith only [h₃,h₅,GrowingPair.flux hy]
  let s := m * (y 3 + y 5 + y 6 + y 7) / (w * E)
  have hw := mul_pos q.hw hE
  have hs : 0 < s := div_pos (mul_pos hm
    (add_pos (add_pos (add_pos (hy.1 3) (hy.1 5)) (hy.1 6)) (hy.1 7))) hw
  have ht : s * w * E = m * (y 3 + y 5 + y 6 + y 7) := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ hw.ne'
  have hs' : s ≤ 1 := by
    apply (div_le_one hw).mpr
    linarith only [hf,q.flux,congrArg (fun t => w * t) he,mul_pos q.hw (hy.1 0),
      mul_pos q.hw (hy.1 7),mul_pos (hk 10) (hy.1 7)]
  let b := (1-s)*n
  have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr hs') hn.le
  let δ := (k 10 - b * m + s * w) / (k 9 + k 10 + m)
  have hd : δ * (k 9 + k 10 + m) = k 10 - b * m + s * w :=
    div_mul_cancel₀ _ (add_pos (add_pos (hk 9) (hk 10)) hm).ne'
  have ha : b * (k 0 + m) - δ * k 8 * y 6 = s * w := by
    apply mul_right_cancel₀ (hy.1 0).ne'
    have h₇ := hy.2 7
    norm_num [envz_field] at h₇
    have hn' : k 4 * y 2 = n * ((k 0 + m) * y 0 + m * y 7) :=
      (load_eq hk hm hy).2.2.1
    have hi : b * ((k 0 + m) * y 0 + m * y 7) = (1-s)*(k 4 * y 2) := by
      rw [hn']; unfold b; ring
    linarith only [hi,congrArg (fun t => δ * t) h₇,congrArg (fun t => t * y 7) hd,
      ht,hf,congrArg (fun t => s * w * t) he,congrArg (fun t => s * t) q.flux]
  have hp : 0 ≤ δ := by
    apply nonneg_of_mul_nonneg_left _ (add_pos (mul_pos (add_pos (add_pos (hk 9) (hk 10)) hm)
      (add_pos (hk 0) hm)) (mul_pos (mul_pos hm (hk 8)) (hy.1 6)))
    linarith only [congrArg (fun t => t * (k 0 + m)) hd,congrArg (fun t => m*t) ha,
      mul_pos (hk 10) (add_pos (hk 0) hm),mul_pos (mul_pos hs q.hw) (hk 0)]
  refine ⟨γ,θ,j,l,w,β,s,δ,q,hn,hs.le,hs',hp,?_,ht,?_⟩
  · linarith only [hd,mul_nonneg hb hm.le]
  intro R x hx
  unfold balancedRow
  rw [q.output,q.stock]
  change _ + _ + (β - δ) * velocity k m E R x 7 = _
  norm_num [velocity,envz_field]
  unfold b n at ha hd
  linarith only [congrArg (fun t => t * x 0) ha,congrArg (fun t => t * x 7) hd,
    congrArg (fun t => t * x 7) q.be,ht,congrArg (fun t => s * w * t) hx]


/-- A fast exit from ADP bounds the whole contrast, even for large
competition. Retaining the free sensor term improves the excess bound. -/
theorem BalanceRow.contrast_bound (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak S (obs y i) (U i))
    (ha : k 3 + k 4 ≤ k 0) :
    U 2 ≤ U 3 + U 6 ∧ (1+n) * (U 0 - U 6) ≤ 2 * U 3 ∧
    ∀ z ∈ S, |γ * obs y 2 z - n * obs y 0 z| ≤ U 2 + n * U 6 := by
  obtain ⟨v,hv,_⟩ := (hu 0).attained
  have hf : Continuous (contrast k y) :=
    (continuous_const.mul (Filters.cont y 0)).sub (continuous_const.mul (Filters.cont y 2))
  obtain ⟨Z,hz⟩ := peak hS.compact ⟨v,hv⟩ hf.continuousOn
  obtain ⟨h₀,h₂,h₀'⟩ := nucleotide_peaks hk hm hy hS hu hz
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
  have hid : (m + k 0) * contrast k y x =
      -(k 1 * (k 0 - (k 3 + k 4))) * obs y 2 x + k 0 * k 2 * obs y 6 x := by
    unfold contrast
    linarith only [hs]
  have ht := congrArg abs hid
  rw [abs_mul,abs_of_pos (add_pos hm (hk 0)),he] at ht
  have hz' : Z ≤ k 1 * U 2 + k 2 * U 6 := by
    apply le_of_mul_le_mul_left _ (add_pos hm (hk 0))
    have hq := mul_nonneg (hk 1).le (sub_nonneg.mpr ha)
    have hh := ht.le.trans (abs_add_le _ _)
    rw [abs_mul,abs_neg,abs_of_nonneg hq,abs_mul (k 0 * k 2),
      abs_of_pos (mul_pos (hk 0) (hk 2))] at hh
    linarith only [hh,h₆,mul_le_mul_of_nonneg_left ((hu 2).bound x hx) hq,
      mul_nonneg (mul_pos (hk 1) (add_pos hm hd')).le (hu 2).pos,
      mul_nonneg (mul_pos hm (hk 2)).le (hu 6).pos]
  have hT' : U 2 ≤ U 3 + U 6 := by
    apply le_of_mul_le_mul_left _ (hk 2)
    linarith only [hz',h₂,mul_nonneg (add_pos hm hd').le (hu 2).pos]
  refine ⟨hT',?_,?_⟩
  · apply le_of_mul_le_mul_left _ (hk 1)
    have hn : n * k 1 ≤ k 2 := q.hn.le.trans (mul_le_of_le_one_left (hk 2).le q.g1)
    rcases le_total (U 0) (U 6) with hi|hi
    · linarith only [mul_nonneg (mul_pos (hk 1) (add_pos zero_lt_one q.hn₀)).le
        (sub_nonneg.mpr hi),mul_nonneg (hk 1).le (hu 3).pos]
    linarith only [h₀,hz',mul_le_mul_of_nonneg_left hT' (hk 1).le,
      mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hi),
      mul_nonneg (hk 0).le (sub_nonneg.mpr hi),mul_nonneg hm.le (hu 0).pos]
  intro z hz₀
  apply le_of_mul_le_mul_left _ (hk 2)
  have heq : k 2 * (γ * obs y 2 z - n * obs y 0 z) = -n * contrast k y z := by
    unfold contrast
    linarith only [congrArg (fun t => t * obs y 2 z) q.hn]
  rw [← abs_of_pos (hk 2),← abs_mul,heq,abs_mul,abs_neg,abs_of_pos q.hn₀,abs_of_pos (hk 2)]
  have hn : n * k 1 ≤ k 2 := q.hn.le.trans (mul_le_of_le_one_left (hk 2).le q.g1)
  linarith only [mul_le_mul_of_nonneg_left ((hz.bound z hz₀).trans hz') q.hn₀.le,
    mul_le_mul_of_nonneg_right hn (hu 2).pos]

end LeanTheory.CRN.Design.Critical.Driven

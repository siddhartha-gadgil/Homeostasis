/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCrossPeak

/-! # Energy of the excess over the input range of two filters -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set


/-- Signed distance to the interval of possible forcing values. -/
def excess (B x : ℝ) := max (x - B) 0 - max (-x - B) 0

variable {B C U x y g H L v u d : ℝ}

/-- The part remaining after subtraction of the excess is the projection. -/
theorem excess_projection (hB : 0 ≤ B) (x : ℝ) :
    |x - excess B x| ≤ B ∧ excess B x * (x - excess B x) = |excess B x| * B := by
  unfold excess
  rcases le_total B x with h|h
  · rw [max_eq_left (by linarith : 0 ≤ x - B),max_eq_right (by linarith : -x - B ≤ 0),
      sub_zero,sub_sub_cancel,abs_of_nonneg hB,abs_of_nonneg (sub_nonneg.mpr h)]
    exact ⟨le_rfl,rfl⟩
  rw [max_eq_right (sub_nonpos.mpr h)]
  rcases le_total (-x) B with h'|h'
  · rw [max_eq_right (sub_nonpos.mpr h')]
    simp [abs_le.mpr ⟨by linarith,h⟩]
  rw [max_eq_left (sub_nonneg.mpr h'),zero_sub,abs_neg,abs_of_nonneg (sub_nonneg.mpr h'),
    show x - -(-x - B) = -B by ring,abs_neg,abs_of_nonneg hB]
  exact ⟨le_rfl,by ring⟩

/-- A smooth affine lower support, exact at the chosen reading. -/
theorem excess_support (hB : 0 ≤ B) (x y : ℝ) :
    excess B x ^ 2 + 2 * excess B x * (y - x) ≤ excess B y ^ 2 := by
  have hi := (le_abs_self (excess B x * (y - excess B y)))
  rw [abs_mul] at hi
  linarith only [hi,(excess_projection hB x).2,
    mul_le_mul_of_nonneg_left (excess_projection hB y).1 (abs_nonneg (excess B x)),
    sq_nonneg (excess B x - excess B y)]

/-- Beyond the forced interval the filter dissipates at least four
times the square of its excess, after division by the static gain. -/
theorem excess_damping (hg : 0 < g) (hL : 4 * g ≤ L) (hB : 0 ≤ B)
    (hd : |d + L * x| ≤ L * B) :
    excess B x * d / g ≤ -4 * excess B x ^ 2 := by
  apply (div_le_iff₀ hg).mpr
  have hi := le_abs_self (excess B x * (d + L * x))
  rw [abs_mul] at hi
  linarith only [hi,mul_le_mul_of_nonneg_left hd (abs_nonneg (excess B x)),
    congrArg (fun t => L * t) (excess_projection hB x).2,
    mul_le_mul_of_nonneg_right hL (sq_nonneg (excess B x))]

/-- A bound on each filter value gives a linear bound on the energy. -/
theorem excess_cost (hg : 0 < g) (hB : 0 ≤ B) (hv : |v| ≤ g * U + B) (u : ℝ) :
    excess B (v - g * u) ^ 2 / g ≤ |excess B (v - g * u)| * (U + |u|) := by
  let z := excess B (v - g * u)
  have hi := le_abs_self (z * (v - g * u))
  rw [abs_mul] at hi
  have ha := abs_sub v (g * u)
  rw [abs_mul,abs_of_pos hg] at ha
  apply (div_le_iff₀ hg).mpr
  have he : z * (v - g * u - z) = |z| * B := (excess_projection hB _).2
  change z ^ 2 ≤ |z| * (U + |u|) * g
  linarith only [he,hi,mul_le_mul_of_nonneg_left
    (ha.trans (add_le_add_left hv _)) (abs_nonneg z)]

/-- Algebra of the joint energy at its maximum. -/
theorem excess_balance {z t a b : ℝ} (hH : 0 < H) (hB : 0 ≤ B)
    (hU : 0 ≤ U)
    (hc : H * U ^ 2 ≤ H * u ^ 2 + (|z| + |t|) * (U + |u|))
    (he : |d + H * u + z + t| ≤ B) (ha : a ≤ -4 * z ^ 2) (hb : b ≤ -4 * t ^ 2)
    (hs : (H * u - z - t) * d + a + b = 0) : H * U ≤ 2 * B := by
  let P := H * |u| + |z| + |t|
  have hp : H * U ≤ P := by
    rcases hU.eq_or_lt with heq|hlt
    · rw [← heq,mul_zero]
      unfold P
      positivity
    apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg hlt (abs_nonneg u))
    unfold P
    linarith only [hc,congrArg (fun r => H * r) (sq_abs u)]
  have hi := le_abs_self ((H * u - z - t) * (d + H * u + z + t))
  rw [abs_mul] at hi
  have hj : |H * u - z - t| ≤ P := by
    have hv := abs_sub (H * u) z
    rw [abs_mul,abs_of_pos hH] at hv
    exact (abs_sub _ _).trans (add_le_add_left hv _)
  have hq : (H * u) ^ 2 + (|z| + |t|) ^ 2 ≤ P * B := by
    linarith only [hi,mul_le_mul hj he (abs_nonneg _)
      ((abs_nonneg _).trans hj),ha,hb,hs,sq_nonneg (z - t),sq_nonneg (|z|-|t|),
      sq_abs z,sq_abs t]
  have hp' : P ^ 2 ≤ 2 * (P * B) := by
    unfold P at *
    linarith only [hq,sq_nonneg (H * |u|-(|z| + |t|)),congrArg (fun r => H ^ 2 * r) (sq_abs u)]
  by_contra! hn
  have ht : 2 * B < P := lt_of_lt_of_le hn hp
  linarith only [hp',mul_pos (show 0 < P by linarith only [ht,hB]) (sub_pos.mpr ht)]

/-- Total energy with zero cost for filter deviations inside the input interval. -/
def filterEnergy (H g f B C u v w : ℝ) :=
  H * u ^ 2 + excess B (v - g * u) ^ 2 / g + excess C (w - f * u) ^ 2 / f

variable {α : Type*} {S : Set α}
  {a b c da db dc : α → ℝ} {f K : ℝ}

/-- Joint maxima may be tested using a smooth lower support for each square. -/
theorem excess_stationary (hg : 0 < g) (hf : 0 < f) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {x : α} (hmax : ∀ y ∈ S, filterEnergy H g f B C (a y) (b y) (c y) ≤
      filterEnergy H g f B C (a x) (b x) (c x))
    {p : ℝ → α} (hp : p 0 = x) (hc : ∀ t, p t ∈ S)
    (ha : HasDerivAt (fun t => a (p t)) (da x) 0)
    (hb : HasDerivAt (fun t => b (p t)) (db x) 0)
    (hd : HasDerivAt (fun t => c (p t)) (dc x) 0) :
    let z := excess B (b x - g * a x)
    let t := excess C (c x - f * a x)
    (H * a x - z - t) * da x + z * db x / g + t * dc x / f = 0 := by
  intro z t
  let F := fun y => H * (a y) ^ 2 +
    (z ^ 2 + 2 * z * ((b y - g * a y) - (b x - g * a x))) / g +
    (t ^ 2 + 2 * t * ((c y - f * a y) - (c x - f * a x))) / f
  have hm : IsLocalMax (fun r => F (p r)) 0 := by
    apply Filter.Eventually.of_forall
    intro r
    change F (p r) ≤ F (p 0)
    rw [hp]
    apply le_trans _ ((hmax _ (hc r)).trans_eq
      (show filterEnergy H g f B C (a x) (b x) (c x) = F x by
        simp [filterEnergy,F,z,t]))
    exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right
      (excess_support hB _ _) hg.le)) (div_le_div_of_nonneg_right
        (excess_support hC _ _) hf.le)
  have h₁ := ((((hb.sub (ha.const_mul g)).sub_const (b x - g * a x)).const_mul
    (2 * z)).const_add (z ^ 2)).div_const g
  have h₂ := ((((hd.sub (ha.const_mul f)).sub_const (c x - f * a x)).const_mul
    (2 * t)).const_add (t ^ 2)).div_const f
  have he := hm.hasDerivAt_eq_zero ((((ha.pow 2).const_mul H).add h₁).add h₂)
  simp only [hp,Nat.cast_ofNat, Nat.reduceSub,pow_one] at he
  field_simp at he ⊢
  linarith only [he]

variable [TopologicalSpace α]

/-- The total forcing controls the peak with factor two, uniformly over
the relative time scales of the two filters. -/
theorem excess_gain (hs : IsCompact S) (ca : ContinuousOn a S) (cb : ContinuousOn b S)
    (cc : ContinuousOn c S)
    (path : ∀ x ∈ S, ∃ p : ℝ → α, p 0 = x ∧ (∀ t, p t ∈ S) ∧
      HasDerivAt (fun t => a (p t)) (da x) 0 ∧
      HasDerivAt (fun t => b (p t)) (db x) 0 ∧ HasDerivAt (fun t => c (p t)) (dc x) 0)
    (hu : Peak S a U) (hg : 0 < g) (hf : 0 < f) (hL : 4 * g ≤ L) (hK : 4 * f ≤ K)
    (hH : 0 < H) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ x ∈ S, |b x| ≤ g * U + B) (hc : ∀ x ∈ S, |c x| ≤ f * U + C)
    (hd : ∀ x ∈ S, da x + H * a x + (b x - g * a x) + (c x - f * a x) = 0)
    (he : ∀ x ∈ S, |db x + L * (b x - g * a x)| ≤ L * B)
    (hi : ∀ x ∈ S, |dc x + K * (c x - f * a x)| ≤ K * C) :
    H * U ≤ 2 * (B + C) := by
  obtain ⟨y,hy,hy'⟩ := hu.attained
  have cont : ContinuousOn (fun x => filterEnergy H g f B C (a x) (b x) (c x)) S := by
    unfold filterEnergy excess
    fun_prop
  obtain ⟨x,hx,hmax⟩ := hs.exists_isMaxOn ⟨y,hy⟩ cont
  obtain ⟨p,hp,hp',ha,hb',hc'⟩ := path x hx
  have hstat := excess_stationary (a := a) (b := b) (c := c) (da := da) (db := db)
    (dc := dc) (H := H) hg hf hB hC (fun _ hz => hmax hz) hp hp' ha hb' hc'
  apply excess_balance hH (add_nonneg hB hC) hu.pos _
    _ (excess_damping hg hL hB (he x hx)) (excess_damping hf hK hC (hi x hx)) hstat
  · have h₀ : H * U ^ 2 ≤ filterEnergy H g f B C (a y) (b y) (c y) := by
      unfold filterEnergy
      rw [← hy',sq_abs]
      exact le_trans (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right (by positivity))
    apply (h₀.trans (hmax hy)).trans
    unfold filterEnergy
    linarith only [excess_cost hg hB (hb x hx) (a x),excess_cost hf hC (hc x hx) (a x)]
  · have hi₀ := (abs_add_le _ _).trans (add_le_add (excess_projection hB (b x - g * a x)).1
      (excess_projection hC (c x - f * a x)).1)
    rw [show da x + H * a x + excess B (b x - g * a x) + excess C (c x - f * a x) =
      -((b x - g * a x - excess B (b x - g * a x)) + (c x - f * a x - excess C (c x - f * a x))) by
        linarith only [hd x hx],abs_neg]
    exact hi₀

end LeanTheory.CRN.Design.Critical.Driven

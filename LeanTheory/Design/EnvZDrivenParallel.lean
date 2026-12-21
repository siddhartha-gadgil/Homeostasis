/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenExchange

/-! # Joint ATP and donor response without a ratio of the two stocks -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}


/-- Both filters exert negative feedback on the same input. -/
theorem parallel_gain {α : Type*} [TopologicalSpace α] {S : Set α}
    {u v du dv : α → ℝ} {L a B U V : ℝ} {w dw : α → ℝ} {K b C W m : ℝ}
    (p : Copy.Center.Pair S u v du dv) (q : Copy.Center.Pair S u w du dw)
    (hu : Peak S u U) (hv : Peak S v V) (hw : Peak S w W)
    (hm : 0 < m) (hL : 0 < L) (hK : 0 < K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : 4 * a ≤ L ^ 2) (h₂ : 4 * b ≤ K ^ 2)
    (hd : ∀ x ∈ S, du x = -m * u x - v x - w x)
    (he : ∀ x ∈ S, |dv x + L * v x - a * u x| ≤ L * B)
    (hf : ∀ x ∈ S, |dw x + K * w x - b * u x| ≤ K * C)
    : (m + a/L + b/K) * U ≤ 3 * (B+C) := by
  have hD (x) (hx : x ∈ S) : |du x| ≤ m * U + V + W := by
    rw [hd x hx]
    apply (abs_sub _ _).trans
    apply add_le_add _ (hw.bound _ hx)
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_neg,abs_of_pos hm]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu.bound _ hx) hm.le) (hv.bound _ hx)
  obtain ⟨hV,hv'⟩ := track p hu hv hL ha h₁ hD he
  obtain ⟨hW,hw'⟩ := track q hu hw hK hb h₂ hD hf
  obtain ⟨z,hz,hz'⟩ := hu.attained
  obtain ⟨g,hg,hc,hg',_⟩ := p.path z hz
  have hstat := stationary (du := du) hz (fun x hx => (hu.bound x hx).trans hz'.ge)
    g hg hc hg'
  rw [hd z hz] at hstat
  have h := (abs_add_le _ _).trans (add_le_add (hv' z hz) (hw' z hz))
  rw [show v z - a / L * u z + (w z - b / K * u z) =
    -((m + a / L + b / K) * u z) by linarith only [hstat],
    abs_neg,abs_mul,abs_of_pos (by positivity : 0 < m + a / L + b / K),hz'] at h
  linarith only [h,hV,hW,mul_nonneg hm.le hu.pos]

/-- A bound on combined ADP stock error and regulator forcing controls
both outer peaks and the donor peak, uniformly in the residence times. -/
theorem parallel_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) {P : ℝ} (hp : ∀ x ∈ S, x 3 ≤ P)
    {V : ℝ} (hv₀ : ∀ x ∈ S, |x 4 - y 4| ≤ V)
    {D : ℝ} (hX : M 0 ≤ D) (hW : P * V / y 4 ≤ D) :
    M 3 ≤ 3 * D ∧ M 5 ≤ 4 * D ∧ M 2 ≤ 4 * D := by
  let L := k 5 * y 4 + k 6 + k 7 + m
  let g := k 7 * (k 5 * y 4) / L
  let W := P * V / y 4
  have ht := mul_pos (hk 5) (hy.1 4)
  have hL : 0 < L := add_pos (add_pos (add_pos ht (hk 6)) (hk 7)) hm
  have hg : 4 * (k 7 * (k 5 * y 4)) ≤ L ^ 2 := by
    have hs : k 5 * y 4 + k 7 ≤ L := by unfold L; linarith only [hk 6,hm]
    nlinarith only [sq_nonneg (k 5 * y 4 - k 7),mul_self_le_mul_self (add_pos ht (hk 7)).le hs]
  have hv := scaled (h 5) (k 7)
  rw [abs_of_pos (hk 7)] at hv
  have he (x) (hx : x ∈ S) :
      |k 7 * speed k m E R 5 x + L * (k 7 * obs y 5 x) -
        k 7 * (k 5 * y 4) * obs y 3 x| ≤ L * (g * W) := by
    have hp := hp x hx
    have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
    have hb := hv₀ x hx
    rw [equation hm hy hS x hx]
    have hi : L * (g * W) = k 7 * k 5 * (P * V) := by
      have hrp := hy.1 4
      unfold g W
      field_simp
    rw [hi]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul hp hb (abs_nonneg _) ((hS.nonneg x hx 3).trans hp))
      (mul_pos (hk 7) (hk 5)).le)
    have hid : k 7 * k 5 * (x 3 * |x 4 - y 4|) = |k 7 * k 5 * (x 3 * (x 4 - y 4))| := by
      rw [abs_mul,abs_of_pos (mul_pos (hk 7) (hk 5)),abs_mul,abs_of_nonneg (hS.nonneg x hx 3)]
    rw [hid]
    apply le_of_eq
    congr 1
    norm_num [rhs,L,obs,Filters.read]
    linear_combination -k 7 * k 5 * y 3 * (hr - hr')
  let K := k 2 + k 3 + k 4 + m
  have hK : 0 < K := add_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) hm
  have hq : 4 * (k 4 * k 2) ≤ K ^ 2 := by
    have hs : k 2 + k 4 ≤ K := by unfold K; linarith only [hk 3,hm]
    nlinarith only [sq_nonneg (k 2 - k 4),mul_self_le_mul_self (add_pos (hk 2) (hk 4)).le hs]
  have hw := scaled (h 2) (-k 4)
  rw [abs_neg,abs_of_pos (hk 4)] at hw
  have hf (x) (hx : x ∈ S) :
      |(-k 4) * speed k m E R 2 x + K * ((-k 4) * obs y 2 x) -
        k 4 * k 2 * obs y 3 x| ≤ K * (k 4 * k 2 / K * M 0) := by
    have hi : (-k 4) * speed k m E R 2 x + K * ((-k 4) * obs y 2 x) -
        k 4 * k 2 * obs y 3 x = k 4 * k 2 * obs y 0 x := by
      rw [equation hm hy hS x hx]
      norm_num [rhs,K]
      linarith only [congrArg (fun t => k 4 * k 2 * t) (conservation hm hy hS hx)]
    rw [hi,abs_mul,abs_of_pos (mul_pos (hk 4) (hk 2)),← mul_assoc,mul_div_cancel₀ _ hK.ne']
    exact mul_le_mul_of_nonneg_left ((h 0).bound x hx) (mul_pos (hk 4) (hk 2)).le
  have hd (x) (hx : x ∈ S) : speed k m E R 3 x =
      -m * obs y 3 x - k 7 * obs y 5 x - -k 4 * obs y 2 x := by
    rw [equation hm hy hS x hx]
    norm_num [rhs]
    ring
  have hY : M 3 ≤ 3 * D := by
    have ha := div_pos (mul_pos (hk 7) ht) hL
    have hb := div_pos (mul_pos (hk 4) (hk 2)) hK
    apply le_of_mul_le_mul_left _ (add_pos (add_pos hm ha) hb)
    have hi := parallel_gain (paired hS y 3 5 (k 7)) (paired hS y 3 2 (-k 4))
      (h 3) hv hw hm hL hK (mul_pos (hk 7) ht).le (mul_pos (hk 4) (hk 2)).le hg hq hd he hf
    unfold g W at hi
    linarith only [hi,mul_le_mul_of_nonneg_left hW ha.le,mul_le_mul_of_nonneg_left hX hb.le,
      mul_nonneg hm.le ((h 0).pos.trans hX)]
  have hc := (cascade_split hk hm hy hS h ((hS.nonneg _ (h 3).attained.choose_spec.1 3).trans
    (hp _ (h 3).attained.choose_spec.1)) hp ((abs_nonneg _).trans
      (hv₀ _ (h 3).attained.choose_spec.1)) hv₀).1
  refine ⟨hY,by linarith only [hc,hW,hY],?_⟩
  have ht' : y 2 / (y 1 + y 2) ≤ 1 :=
    (div_le_one (add_pos (hy.1 1) (hy.1 2))).mpr (by linarith only [hy.1 1])
  linarith only [nucleotide_atp hk hm hy hS h,hX,hY,
    mul_le_mul_of_nonneg_right ht' (add_nonneg (h 0).pos (h 3).pos)]

end LeanTheory.CRN.Design.Critical.Driven

/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCoupled

/-! # Coupled nucleotide tracking in the donor estimate -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}


/-- Both filters exert negative feedback on the same input. -/
theorem coupled_gain {α : Type*} [TopologicalSpace α] {S : Set α}
    {u v du dv : α → ℝ} {L a B U V : ℝ} {w : α → ℝ} {g C W m : ℝ}
    (p : Copy.Center.Pair S u v du dv)
    (hu : Peak S u U) (hv : Peak S v V) (hw : Peak S w W)
    (hm : 0 < m) (hL : 0 < L) (hg : 0 < g)
    (ha : 0 ≤ a) (h₁ : 4 * a ≤ L ^ 2)
    (hd : ∀ x ∈ S, du x = -m * u x - v x - w x)
    (he : ∀ x ∈ S, |dv x + L * v x - a * u x| ≤ L * B)
    (hf : (∀ x ∈ S, |du x| ≤ m * U + V + W) →
      W ≤ g * U + C ∧ ∀ x ∈ S, |w x - g * u x| ≤ C + (m * U + V + W) / 4)
    : (m + a/L + g) * U ≤ 3 * (B+C) := by
  have hD (x) (hx : x ∈ S) : |du x| ≤ m * U + V + W := by
    rw [hd x hx]
    apply (abs_sub _ _).trans
    apply add_le_add _ (hw.bound _ hx)
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_neg,abs_of_pos hm]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu.bound _ hx) hm.le) (hv.bound _ hx)
  obtain ⟨hV,hv'⟩ := track p hu hv hL ha h₁ hD he
  obtain ⟨hW,hw'⟩ := hf hD
  obtain ⟨z,hz,hz'⟩ := hu.attained
  obtain ⟨path,hg,hc,hg',_⟩ := p.path z hz
  have hstat := stationary (du := du) hz (fun x hx => (hu.bound x hx).trans hz'.ge)
    path hg hc hg'
  rw [hd z hz] at hstat
  have h := (abs_add_le _ _).trans (add_le_add (hv' z hz) (hw' z hz))
  rw [show v z - a / L * u z + (w z - g * u z) =
    -((m + a / L + g) * u z) by linarith only [hstat],
    abs_neg,abs_mul,abs_of_pos (by positivity : 0 < m + a / L + g),hz'] at h
  linarith only [h,hV,hW,mul_nonneg hm.le hu.pos]

/-- A bound on removal complex displacement and regulator forcing controls
both outer peaks and the donor peak, uniformly in the residence times. -/
theorem coupled_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) {P : ℝ} (hp : ∀ x ∈ S, x 3 ≤ P)
    {V : ℝ} (hv₀ : ∀ x ∈ S, |x 4 - y 4| ≤ V)
    {D : ℝ} (ha : k 3 + k 4 ≤ k 0) (hX : M 6 ≤ D) (hW : P * V / y 4 ≤ D) :
    M 3 ≤ 3 * D ∧ M 5 ≤ 4 * D := by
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
  have he₁ (x) (hx : x ∈ S) :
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
  let P₀ := k 0 + m
  let d := k 3 + k 4 + m
  let K := k 1 + k 2 + d
  let b := k 1 * (k 0 - (k 3 + k 4))
  let a := k 4 * k 2
  let e := P₀*K-b
  have hP : 0 < P₀ := add_pos (hk 0) hm
  have hD : 0 < d := add_pos (add_pos (hk 3) (hk 4)) hm
  have hK : 0 < K := add_pos (add_pos (hk 1) (hk 2)) hD
  have hb : 0 ≤ b := mul_nonneg (hk 1).le (sub_nonneg.mpr ha)
  have ha₀ : 0 < a := mul_pos (hk 4) (hk 2)
  have he : e = P₀*k 2 + (P₀+k 1)*d := by unfold e P₀ K b d; ring
  have he₀ : 0 < e := he.symm ▸ add_pos (mul_pos hP (hk 2)) (mul_pos (add_pos hP (hk 1)) hD)
  let r := P₀*a/e
  have hr : 0 < r := div_pos (mul_pos hP ha₀) he₀
  have hr' : e*r = P₀*a := mul_div_cancel₀ _ he₀.ne'
  have hq : 4*(P₀^2+b)*r ≤ P₀*e := by
    have hi : P₀^2+b ≤ P₀*(P₀+k 1) := by
      unfold b P₀
      linarith only [mul_pos (hk 1) hD,show d = k 3 + k 4 + m from rfl,
        mul_pos (hk 1) (add_pos (add_pos (hk 3) (hk 4)) hm)]
    have hj : (P₀^2+b)*a ≤ (P₀*k 2)*((P₀+k 1)*d) := by
      unfold a
      linarith only [mul_le_mul_of_nonneg_right hi (mul_pos (hk 4) (hk 2)).le,
        mul_le_mul_of_nonneg_left (show k 4 ≤ d by unfold d; linarith only [hk 3,hm])
          (mul_pos (mul_pos hP (hk 2)) (add_pos hP (hk 1))).le]
    have hv : 4*(P₀^2+b)*a ≤ e^2 := by
      rw [he]
      linarith only [hj,sq_nonneg (P₀*k 2 - (P₀+k 1)*d)]
    apply le_of_mul_le_mul_left _ he₀
    linarith only [mul_le_mul_of_nonneg_left hv hP.le,
      congrArg (fun t => 4*(P₀^2+b)*t) hr']
  let Z := fun x => k 4 * (k 2 * obs y 0 x - k 1 * obs y 2 x)
  let dZ := fun x => k 4 * (k 2 * speed k m E R 0 x - k 1 * speed k m E R 2 x)
  have hpair : Copy.Center.Pair S (obs y 3) Z (speed k m E R 3) dZ := by
    refine ⟨hS.compact,(cont y 3).continuousOn,(continuous_const.mul
      ((continuous_const.mul (cont y 0)).sub (continuous_const.mul (cont y 2)))).continuousOn,?_⟩
    intro x hx
    obtain ⟨f,hf,hc,hd⟩ := hS.lift x hx
    have h' := hd 0
    rw [hf] at h'
    exact ⟨f,hf,hc,Filters.derivative y 3 h',
      (((Filters.derivative y 0 h').const_mul (k 2)).sub
        ((Filters.derivative y 2 h').const_mul (k 1))).const_mul (k 4)⟩
  have hw := scaled (h 2) (-k 4)
  rw [abs_neg,abs_of_pos (hk 4)] at hw
  have hf (x) (hx : x ∈ S) : -k 4 * speed k m E R 2 x =
      a * obs y 3 x + Z x - K * (-k 4 * obs y 2 x) := by
    rw [equation hm hy hS x hx]
    norm_num [rhs,a,Z,K,d]
    linarith only [congrArg (fun t => k 4 * k 2 * t) (conservation hm hy hS hx)]
  have hz (x) (hx : x ∈ S) : |dZ x + P₀ * Z x - b * (-k 4 * obs y 2 x)| ≤ P₀*a*M 6 := by
    have hi : dZ x + P₀ * Z x - b * (-k 4 * obs y 2 x) = k 0*a*obs y 6 x := by
      unfold dZ
      rw [equation hm hy hS x hx,equation hm hy hS x hx]
      norm_num [rhs,a,Z,P₀,b]
      ring
    rw [hi,abs_mul,abs_of_pos (mul_pos (hk 0) ha₀)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hm.le) ha₀.le)
      ((h 6).bound x hx) (abs_nonneg _) (mul_pos hP ha₀).le
  have hd (x) (hx : x ∈ S) : speed k m E R 3 x =
      -m * obs y 3 x - k 7 * obs y 5 x - -k 4 * obs y 2 x := by
    rw [equation hm hy hS x hx]
    norm_num [rhs]
    ring
  have hY : M 3 ≤ 3 * D := by
    have ha := div_pos (mul_pos (hk 7) ht) hL
    apply le_of_mul_le_mul_left _ (add_pos (add_pos hm ha) hr)
    have hi := coupled_gain (paired hS y 3 5 (k 7)) (h 3) hv hw hm hL hr
      (mul_pos (hk 7) ht).le hg hd he₁ (C := r*M 6) (fun hdu => by
        obtain ⟨h₁,h₂⟩ := coupled_track (paired hS y 3 2 (-k 4)) hpair (h 3) hw
          hP hK ha₀ hb he₀ hr hr' hq hdu hf hz
        rw [mul_add] at h₁
        exact ⟨h₁,h₂⟩)
    unfold g W at hi
    linarith only [hi,mul_le_mul_of_nonneg_left hW ha.le,mul_le_mul_of_nonneg_left hX hr.le,
      mul_nonneg hm.le ((h 6).pos.trans hX)]
  have hc := (cascade_split hk hm hy hS h ((hS.nonneg _ (h 3).attained.choose_spec.1 3).trans
    (hp _ (h 3).attained.choose_spec.1)) hp ((abs_nonneg _).trans
      (hv₀ _ (h 3).attained.choose_spec.1)) hv₀).1
  exact ⟨hY,by linarith only [hc,hW,hY]⟩

end LeanTheory.CRN.Design.Critical.Driven

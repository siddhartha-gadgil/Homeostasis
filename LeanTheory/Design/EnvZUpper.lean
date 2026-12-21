/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZPairing
public import LeanTheory.Design.EnvZEnergy

/-! # Nonlinear upper bound for the EnvZ invariant pairing
The cap is chosen separately for the two terms in the derivative of j.
Here J is a positive lower bound on j, and K is the sum of the two
exit rates from the removal complex.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase
open MeasureTheory

/-- Common slope and relative error coefficient for the cap at M/A. -/
def capSlope (B K L J M r : ℝ) : ℝ := M / J * (1 + L) + r / J * (B * L + K)

/-- Coefficient of the integrated squared majorant. The last argument is A/k. -/
def loss (B K L J m E N r : ℝ) : ℝ :=
  (B * L + m) * (1 + (1 + L)) + B * (capSlope B K L J N r * (1 + L)) +
    2 * K * capSlope B K L J (B * E) r

/-- A common majorant P for the speeds and the logarithmic derivative
gives matching error and slope constants. -/
theorem cap_majorant {Y : Type*} [Nonempty Y] (x z d a j da P : Y → ℝ)
    (A k M B K C L J : ℝ) (ha : 0 < A) (hk : 0 < k) (hm : 0 < M)
    (hb : 0 ≤ B) (hK : 0 ≤ K) (hl : 0 ≤ L) (hJ : 0 < J)
    (hz : Tracks x z L (fun y => L * P y)) (hd : Tracks x d (1 + L) (fun y => L * P y))
    (hpos : ∀ y, 0 < a y) (hj : ∀ y, J ≤ j y)
    (hsrc : ∀ y, j y = B * z y + K * x y)
    (he : ∀ y, da y = j y - C * a y - k * a y * (a y - d y))
    (hq : ∀ y, |da y / (k * a y)| ≤ P y) :
    let M' := capSlope B K L J M (A / k)
    Tracks x (fun y => capped A k M (a y)) M' (fun y => M' * P y) := by
  have h := cap_tracking x z d a j da _ A k M B K C L J ha hk hm hb hK hl hJ hz hd
    hpos hj hsrc he
  rw [show A / (k * J) = A / k / J by ring] at h
  apply h.weaken
  intro y
  have hn := (abs_nonneg _).trans (hq y)
  unfold capSlope
  linarith only [mul_le_mul_of_nonneg_left (hq y) (show 0 ≤ M / J by positivity),
    show 0 ≤ A / k / J * K * P y by positivity]

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (ν : Measure Y) [IsFiniteMeasure ν]

/-- Integrate the pointwise sign at the small cap, leaving the large cap in
the free-EnvZ term. -/
theorem split_caps (x z a dx dz dd R : Y → ℝ) (A k B K m E N : ℝ)
    (ha : 0 < A) (hk : 0 < k) (hb : 0 < B) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hE : 0 < E) (hN : 0 < N)
    (cx : Continuous x) (cz : Continuous z) (ca : Continuous a)
    (cdx : Continuous dx) (cdz : Continuous dz) (cdd : Continuous dd) (cr : Continuous R)
    (hx : ∀ y, 0 ≤ x y) (hz : ∀ y, z y ≤ E) (hpos : ∀ y, 0 < a y)
    (hn : ∀ y, A * a y ≤ N) (he : ∀ y, dx y = B * z y - m * x y - A * a y) :
    (∫ y, (B * z y - m * x y) * dd y +
      (B * dz y + K * dx y) * (A / k * Real.log (a y)) + R y ∂ν) ≤
    (∫ y, dd y * (B * z y - m * x y) ∂ν) +
      B * (∫ y, dz y * capped A k N (a y) ∂ν) +
      K * (∫ y, dx y * capped A k (B * E) (a y) ∂ν) + ∫ y, R y ∂ν := by
  have ci (f : Y → ℝ) (h : Continuous f) : Integrable f ν :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cp (M : ℝ) (hM : 0 < M) : Continuous (fun y => capped A k M (a y)) := by
    unfold capped
    fun_prop (disch := exact fun y => (lt_min (hpos y) (div_pos hM ha)).ne')
  have c₁ := ci (fun y => dd y * (B * z y - m * x y)) (by fun_prop)
  have c₂ := ci (fun y => B * (dz y * capped A k N (a y))) (by have := cp N hN; fun_prop)
  have c₃ := ci (fun y => K * (dx y * capped A k (B * E) (a y)))
    (by have := cp (B * E) (mul_pos hb hE); fun_prop)
  have h₁ := integral_add (c₁.add c₂) c₃
  have h₂ := integral_add ((c₁.add c₂).add c₃) (ci R cr)
  simp only [Pi.add_apply] at h₁ h₂
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add c₁ c₂,
    ← h₁, ← h₂]
  apply integral_mono
  · apply ci
    fun_prop (disch := exact fun y => (hpos y).ne')
  · exact ((c₁.add c₂).add c₃).add (ci R cr)
  intro y
  have heq : capped A k N (a y) = A / k * Real.log (a y) := by
    rw [capped, min_eq_left ((le_div_iff₀ ha).mpr (by rw [mul_comm]; exact hn y))]
  dsimp only
  rw [heq, he y]
  linarith only [mul_le_mul_of_nonneg_left
    (capped_sign A k B E (z y) m (x y) (a y) ha hk hb hE (hz y) hm (hx y)) hK]


/-- Quantitative upper bound for the nonlinear part of the phase calculation.
P bounds the three observed speeds, the tracking error divided by L,
and the logarithmic velocity divided by k. -/
theorem nonlinear [Nonempty Y] (φ : C(ℝ × Y, Y)) (h₀ : ∀ z, φ (0, z) = z)
    (hp : ∀ t, MeasurePreserving (fun z => φ (t, z)) ν ν)
    (x z d a j dx dz dd da P : Y → ℝ) (A k B K C m E N J L : ℝ)
    (ha : 0 < A) (hk : 0 < k) (hb : 0 < B) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hE : 0 < E) (hN : 0 < N) (hJ : 0 < J) (hl : 0 ≤ L)
    (cx : Continuous x) (cz : Continuous z) (cd : Continuous d) (ca : Continuous a)
    (cdx : Continuous dx) (cdz : Continuous dz) (cdd : Continuous dd)
    (cda : Continuous da) (cP : Continuous P)
    (hx : ∀ y, 0 ≤ x y) (hz : ∀ y, z y ≤ E) (hpos : ∀ y, 0 < a y)
    (hn : ∀ y, A * a y ≤ N) (he : ∀ y, dx y = B * z y - m * x y - A * a y)
    (hj : ∀ y, J ≤ j y) (hsrc : ∀ y, j y = B * z y + K * x y)
    (hbal : ∀ y, da y = j y - C * a y - k * a y * (a y - d y))
    (hx' : ∀ y t, HasDerivAt (fun s => x (φ (s, y))) (dx (φ (t, y))) t)
    (hz' : ∀ y t, HasDerivAt (fun s => z (φ (s, y))) (dz (φ (t, y))) t)
    (hd' : ∀ y t, HasDerivAt (fun s => d (φ (s, y))) (dd (φ (t, y))) t)
    (hzt : Tracks x z L (fun y => L * P y)) (hdt : Tracks x d (1 + L) (fun y => L * P y))
    (hqx : ∀ y, |dx y| ≤ P y) (hqz : ∀ y, |dz y| ≤ P y)
    (hqd : ∀ y, |dd y| ≤ P y) (hqa : ∀ y, |da y / (k * a y)| ≤ P y) :
    (∫ y, (B * z y - m * x y) * dd y +
      (B * dz y + K * dx y) * (A / k * Real.log (a y)) + A * da y ^ 2 / (k * a y) ∂ν) ≤
    loss B K L J m E N (A / k) * (∫ y, P y ^ 2 ∂ν) +
      ∫ y, A * da y ^ 2 / (k * a y) ∂ν := by
  have hP (y : Y) := (abs_nonneg _).trans (hqx y)
  have cr : Continuous (fun y => A * da y ^ 2 / (k * a y)) := by
    fun_prop (disch := exact fun y => mul_ne_zero hk.ne' (hpos y).ne')
  apply (split_caps ν x z a dx dz dd _ A k B K m E N ha hk hb hK hm hE hN
    cx cz ca cdx cdz cdd cr hx hz hpos hn he).trans
  have cp (M : ℝ) (hM : 0 < M) : Continuous (fun y => capped A k M (a y)) := by
    unfold capped
    fun_prop (disch := exact fun y => (lt_min (hpos y) (div_pos hM ha)).ne')
  have ht (M : ℝ) (hM : 0 < M) := cap_majorant x z d a j da P A k M B K C L J
    ha hk hM hb.le hK hl hJ hzt hdt hpos hj hsrc hbal hqa
  have hd := pairing_bound ν φ h₀ hp x d (fun y => B * z y - m * x y) dx dd P
    (1 + L) (B * L + m) (by positivity) (by positivity) cx cd (by fun_prop) cdx cdd cP
    hx' hd' (hdt.weaken (fun y => by linarith [hP y])) (hzt.affine hb.le hm hP) hqx hqd
  have h₁ := pairing_bound ν φ h₀ hp x z _ dx dz P L _ hl
    (show 0 ≤ capSlope B K L J N (A / k) by unfold capSlope; positivity)
    cx cz (cp N hN) cdx cdz cP hx' hz' hzt (ht N hN) hqx hqz
  have hid : Tracks x x 1 (fun _ => 0) := ⟨id, by simp, by simp⟩
  have h₂ := pairing_bound ν φ h₀ hp x x _ dx dx P 1 _ (by norm_num)
    (show 0 ≤ capSlope B K L J (B * E) (A / k) by unfold capSlope; positivity)
    cx cx (cp _ (mul_pos hb hE)) cdx cdx cP hx' hx'
    (hid.weaken (fun y => by simpa using hP y)) (ht _ (mul_pos hb hE)) hqx hqx
  unfold loss
  linarith only [hd, mul_le_mul_of_nonneg_left h₁ hb.le, mul_le_mul_of_nonneg_left h₂ hK]

end LeanTheory.CRN.Design.Phase

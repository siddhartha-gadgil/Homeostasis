import LeanTheory.Design.EnvZGrowth
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace GlobalEnvZ
noncomputable section

/-- A supporting line at any point, via the mean value theorem. -/
theorem supporting {F g : ℝ → ℝ} (hf : ∀ t, HasDerivAt F (g t) t)
    (hg : Monotone g) (x y : ℝ) :
    (x - y) * g y ≤ F x - F y := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  rcases lt_trichotomy y x with h | h | h
  · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F g h hc.continuousOn (fun t _ => hf t)
    have he' := (eq_div_iff (sub_pos.mpr h).ne').mp he
    linarith only [he', mul_le_mul_of_nonneg_left (hg ht.1.le) (sub_pos.mpr h).le]
  · subst x
    simp
  · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F g h hc.continuousOn (fun t _ => hf t)
    have he' := (eq_div_iff (sub_pos.mpr h).ne').mp he
    linarith only [he', mul_le_mul_of_nonneg_left (hg ht.2.le) (sub_pos.mpr h).le]

/-- The lower bound on the error in a supporting line for slope bound 4/3. -/
theorem supportingGap {F g : ℝ → ℝ} (hf : ∀ t, HasDerivAt F (g t) t)
    (hg : Monotone g) (hl : ∀ x y, x ≤ y → g y - g x ≤ 4 / 3 * (y - x))
    (x y : ℝ) : (x-y)*g y + 3/8*(g x-g y)^2 ≤ F x - F y := by
  have hb : ∀ t : ℝ, HasDerivAt (fun v => 2/3*v^2 - F v) (4/3*t - g t) t := by
    intro t
    convert (((hasDerivAt_id' t).pow 2).const_mul (2/3 : ℝ)).sub (hf t) using 1
    simp
    ring
  have hm : Monotone (fun t => 4/3*t - g t) := by
    intro x y h
    dsimp
    linarith only [hl x y h]
  let u := x - 3/4*(g x - g y)
  have ha := supporting hf hg u y
  have hc := supporting hb hm u x
  dsimp [u] at ha hc
  linarith only [ha,hc]

/-- The four-stage filter estimate, including the sharp endpoint coefficient. -/
theorem fourStage {F g : ℝ → ℝ} (hf : ∀ t, HasDerivAt F (g t) t)
    (hg : Monotone g) (hl : ∀ x y, x ≤ y → g y - g x ≤ 4 / 3 * (y - x))
    (w z t u c : ℝ) :
    (w-z)*g z + (z-t)*g t + (t-u)*g u + (u-c)*g c ≤
      (w-c)*g c + (w-c)^2/2 := by
  have h := supportingGap hf hg hl
  have b : (g z-g c)^2 ≤ 3*((g z-g t)^2+(g t-g u)^2+(g u-g c)^2) := by
    linarith only [sq_nonneg (g z-g t-(g t-g u)), sq_nonneg (g t-g u-(g u-g c)),
      sq_nonneg (g z-g t-(g u-g c))]
  linarith only [h z t, h t u, h u c, h c z, b, sq_nonneg (w-c-(g z-g c))]

#print axioms fourStage


/-- The scalar inequality for the reciprocal estimate in note 19.
Here the first argument is the deviation of the input from one. -/
theorem reciprocalScalar (u x : ℝ) (hu : 0 ≤ 1+u) (hx : 0 ≤ x) :
    u^2 - (1+u)*(x+1-2*min (4*x/3) (Real.sqrt x)) ≥
      (u^2-(x-1)^2)/2 - (u-(x-1))^2/6 +
      ((max (-u) 0)^2-(max (-(x-1)) 0)^2)/2 := by
  have hs := Real.sq_sqrt hx
  have hn := Real.sqrt_nonneg x
  by_cases hv : 1 ≤ x
  · have hk : 1 ≤ Real.sqrt x := by nlinarith
    have hmin : Real.sqrt x ≤ 4*x/3 := by nlinarith [sq_nonneg (Real.sqrt x-1)]
    rw [min_eq_right hmin, max_eq_right (show -(x-1) ≤ 0 by linarith)]
    by_cases ha : 0 ≤ u
    · rw [max_eq_right (neg_nonpos.mpr ha)]
      have h1 := sq_nonneg (u-(x-1)+3/2*(Real.sqrt x-1))
      have h2 := mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (Real.sqrt x-1))
      linarith only [h1,h2,sq_nonneg (Real.sqrt x-1),hs,
        congrArg (fun v => u*v) hs, congrArg (fun v => Real.sqrt x*v) hs]
    · rw [max_eq_left (by linarith : 0 ≤ -u)]
      have h1 : 0 ≤ x+1-2*Real.sqrt x := by nlinarith [sq_nonneg (Real.sqrt x-1)]
      have h2 : x+1-2*Real.sqrt x ≤ (x-1)^2/4 := by
        have h3 : 0 ≤ (Real.sqrt x+1)^2-4 := by nlinarith
        have h4 := mul_nonneg h3 (sq_nonneg (Real.sqrt x-1))
        linarith only [hs, h4, congrArg (fun v => v^2) hs]
      linarith only [h2, mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) h1,
        sq_nonneg (u-(x-1)),sq_nonneg (x-1)]
  rw [max_eq_left (show 0 ≤ -(x-1) by linarith)]
  by_cases hb : 1/3 ≤ x
  · have h1 : x+1-2*min (4*x/3) (Real.sqrt x) ≤ (x-1)^2 := by
      rcases le_total (4*x/3) (Real.sqrt x) with h | h
      · rw [min_eq_left h]
        linarith only [mul_nonneg hx (sub_nonneg.mpr hb)]
      · rw [min_eq_right h]
        have h2 : Real.sqrt x ≤ 1 := by nlinarith
        have h3 : (1-Real.sqrt x)^2 ≤ (1-x)^2 := by
          apply pow_le_pow_left₀ (by linarith) _ 2
          nlinarith
        linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hu
    by_cases ha : 0 ≤ u
    · rw [max_eq_right (neg_nonpos.mpr ha)]
      linarith only [h2, sq_nonneg (2*u+(x-1)), mul_nonneg ha (mul_nonneg hx
        (sub_nonneg.mpr (le_of_not_ge hv)))]
    · rw [max_eq_left (show 0 ≤ -u by linarith)]
      linarith only [h2, sq_nonneg (u-(x-1)),
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) (sq_nonneg (x-1))]
  have hm : 4*x/3 ≤ Real.sqrt x := by
    nlinarith [mul_nonneg hx (sub_nonneg.mpr (le_of_not_ge hb))]
  rw [min_eq_left hm]
  by_cases ha : 0 ≤ u
  · rw [max_eq_right (neg_nonpos.mpr ha)]
    linarith only [sq_nonneg (u-1/2+x),sq_nonneg x]
  · rw [max_eq_left (show 0 ≤ -u by linarith)]
    linarith only [sq_nonneg (7*x-2),sq_nonneg u,
      mul_nonneg (show 0 ≤ -u by linarith) (show 0 ≤ 1-2*x by linarith)]

#print axioms reciprocalScalar
/-- Increasing test function for the reciprocal bound, extended linearly to negative inputs. -/
def filterTest (x : ℝ) := min (4*x/3) (Real.sqrt x) - 1

theorem filterSlope (x y : ℝ) (h : x ≤ y) :
    filterTest y - filterTest x ≤ 4 / 3 * (y - x) := by
  unfold filterTest
  rcases le_or_gt (4*x/3) (Real.sqrt x) with he | he
  · rw [min_eq_left he]
    linarith only [min_le_left (4*y/3) (Real.sqrt y)]
  · rw [min_eq_right he.le]
    have hx : 0 ≤ x := by linarith [Real.sqrt_nonneg x]
    have h1 := Real.sq_sqrt hx
    have h2 := Real.sq_sqrt (hx.trans h)
    have h3 : 3/4 ≤ Real.sqrt x := by nlinarith [Real.sqrt_nonneg x]
    have h4 := mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt h))
      (show 0 ≤ Real.sqrt y + Real.sqrt x - 3/4 by linarith [Real.sqrt_nonneg y])
    linarith only [h4,h1,h2,min_le_right (4*y/3) (Real.sqrt y)]

/-- Instantiation for the nonlinear stage of the EnvZ filter estimate. -/
theorem envZChain (w z t u c : ℝ) :
    (w-z)*filterTest z + (z-t)*filterTest t + (t-u)*filterTest u + (u-c)*filterTest c ≤
      (w-c)*filterTest c + (w-c)^2/2 := by
  have hc : Continuous filterTest := by
    unfold filterTest
    fun_prop
  have hg : Monotone filterTest := by
    intro x y h
    exact sub_le_sub (min_le_min (by linarith : 4*x/3 ≤ 4*y/3)
      (Real.sqrt_le_sqrt h)) le_rfl
  apply fourStage (F := fun v => ∫ x in (0 : ℝ)..v, filterTest x) _ hg filterSlope
  intro v
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

#print axioms envZChain
end
end GlobalEnvZ

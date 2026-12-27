import NetSlowCoreDirection
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section

open TauCeti
open scoped Interval

theorem flux_floor {γ : ℝ → ℂ} {a b : ℝ} {X Y : ℂ → ℝ} {q : ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hX : ContDiff ℝ 1 X) (hY : ContDiff ℝ 1 Y)
    (neg : ∀ z, fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I ≤ -q) :
    volume.real (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b))*q ≤
      |∫ t in a..b, X (γ t)*(deriv γ t).im - Y (γ t)*(deriv γ t).re| := by
  let D := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  have h := hγ.isJordanCurve_image_uIcc hab hclosed hinj
  obtain ⟨_,hi,eq⟩ := Green.green_ac_flux_jordan hab hγ hclosed hinj isOpen_univ
    (subset_univ _) hX.contDiffOn hY.contDiffOn
  have hc : IntegrableOn (fun _ => -q) D volume :=
    integrableOn_const (h.measure_filledHull_sdiff_lt_top volume).ne
  have cmp := setIntegral_mono_on hi hc h.isClosed.isOpen_filledHull_sdiff.measurableSet
    (fun z _ => neg z)
  rw [setIntegral_const,smul_eq_mul] at cmp
  rw [eq,abs_mul]
  have sg : |(Contour.jordanSign γ a b : ℝ)| = 1 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with s|s <;> simp [s]
  rw [sg,one_mul]
  apply le_trans _ (neg_le_abs _)
  linarith only [cmp]

#print axioms flux_floor
end
end GlobalEnvZ.Crossing.Net.SlowCore

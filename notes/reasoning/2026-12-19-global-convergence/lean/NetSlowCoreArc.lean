import NetSlowCoreChord
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open TauCeti
open scoped Interval
variable {γ : ℝ → ℂ} {a b r : ℝ} {p : ℂ}

def arcFlux (F G : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :=
  F (γ t)*(deriv γ t).im-G (γ t)*(deriv γ t).re

def orientation (γ : ℝ → ℂ) (a b : ℝ) : ℝ :=
  Contour.jordanSign (loopArc γ a b) a (b+1)

theorem Excursion.orient (h : Excursion γ a b p r) (cg : ContDiff ℝ 1 γ) :
    orientation γ a b = 1 ∨ orientation γ a b = -1 := by
  rcases (loop_ac h.lt.le cg).jordanSign_eq_one_or_neg_one
    (h.lt.trans (lt_add_one b)) (loop_close h.lt.le) h.simple with e|e <;> simp [orientation,e]

theorem Excursion.split (h : Excursion γ a b p r) (cg : ContDiff ℝ 1 γ)
    {F G : ℂ → ℝ} (cf : ContDiff ℝ 1 F) (cg' : ContDiff ℝ 1 G)
    (neg : ∀ z, fderiv ℝ F z 1+fderiv ℝ G z Complex.I ≤ 0) :
    orientation γ a b*((∫ t in a..b, arcFlux F G γ t)+
      ∫ t in b..b+1, arcFlux F G (bridge γ a b) t) ≤ 0 := by
  let y := loopArc γ a b
  have hl := h.lt.trans (lt_add_one b)
  obtain ⟨i,j,e⟩ := Green.green_ac_flux_jordan hl (loop_ac h.lt.le cg)
    (loop_close h.lt.le) h.simple isOpen_univ (subset_univ _) cf.contDiffOn cg'.contDiffOn
  have area := (loop_ac h.lt.le cg).isJordanCurve_image_uIcc hl (loop_close h.lt.le) h.simple
  have non := setIntegral_nonpos (μ := volume)
    (s := filledHull (y '' uIcc a (b+1)) \ (y '' uIcc a (b+1))) area.isClosed.isOpen_filledHull_sdiff.measurableSet (fun z _ => neg z)
  have sg : orientation γ a b * orientation γ a b = 1 := by
    rcases h.orient cg with u|u <;> simp [u]
  change (∫ t in a..b+1, arcFlux F G y t) = orientation γ a b*_ at e
  change IntervalIntegrable (arcFlux F G y) volume a (b+1) at i
  have i1 : IntervalIntegrable (arcFlux F G y) volume a b := by
    apply i.mono_set
    rw [uIcc_of_le h.lt.le,uIcc_of_le hl.le]
    exact Icc_subset_Icc le_rfl (lt_add_one b).le
  have i2 : IntervalIntegrable (arcFlux F G y) volume b (b+1) := by
    apply i.mono_set
    rw [uIcc_of_le (lt_add_one b).le,uIcc_of_le hl.le]
    exact Icc_subset_Icc h.lt.le le_rfl
  have left : (∫ t in a..b, arcFlux F G γ t) = ∫ t in a..b, arcFlux F G y t := by
    refine intervalIntegral.integral_congr_uIoo fun t ht => ?_
    rw [uIoo_of_le h.lt.le] at ht
    have eq : y =ᶠ[𝓝 t] γ := (eventually_lt_nhds ht.2).mono fun _ l => loop_left l.le
    unfold arcFlux
    rw [eq.deriv_eq,eq.eq_of_nhds]
  have right : (∫ t in b..b+1, arcFlux F G (bridge γ a b) t) = ∫ t in b..b+1, arcFlux F G y t := by
    refine intervalIntegral.integral_congr_uIoo fun t ht => ?_
    rw [uIoo_of_le (lt_add_one b).le] at ht
    have eq : y =ᶠ[𝓝 t] bridge γ a b := (eventually_gt_nhds ht.1).mono fun _ l => loop_right l.le
    unfold arcFlux
    rw [eq.deriv_eq,eq.eq_of_nhds]
  rw [left,right,intervalIntegral.integral_add_adjacent_intervals i1 i2,e,← mul_assoc,sg,one_mul]
  exact non

#print axioms Excursion.split
end
end GlobalEnvZ.Crossing.Net.SlowCore

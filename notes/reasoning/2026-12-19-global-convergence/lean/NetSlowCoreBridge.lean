import NetSlowCoreArc
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open TauCeti
open scoped Interval
variable {γ : ℝ → ℂ} {a b r : ℝ} {p : ℂ}

theorem bridge_deriv (t : ℝ) : deriv (bridge γ a b) t = γ a-γ b := by
  have e := (((hasDerivAt_id' t).sub_const b).smul_const (γ a-γ b)).const_add (γ b)
  have d : HasDerivAt (bridge γ a b) (γ a-γ b) t := by
    unfold bridge
    rw [one_smul] at e
    exact e
  exact d.deriv

theorem bridge_norm {M : ℝ} (ha : ‖γ a‖ ≤ M) (hb : ‖γ b‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc b (b+1)) : ‖bridge γ a b t‖ ≤ M := by
  rw [bridge,show γ b+(t-b) • (γ a-γ b)=(1-(t-b)) • γ b+(t-b) • γ a by module]
  apply (norm_add_le _ _).trans
  have u : 0 ≤ 1-(t-b) := by linarith [ht.2]
  have v := sub_nonneg.mpr ht.1
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg u,abs_of_nonneg v]
  linarith only [mul_le_mul_of_nonneg_left hb u,mul_le_mul_of_nonneg_left ha v]

theorem Excursion.arc_bound (h : Excursion γ a b p r) (cg : ContDiff ℝ 1 γ)
    {F G : ℂ → ℝ} (cf : ContDiff ℝ 1 F) (cg' : ContDiff ℝ 1 G)
    (neg : ∀ z, fderiv ℝ F z 1+fderiv ℝ G z Complex.I ≤ 0)
    {M L : ℝ} (ha : ‖γ a‖ ≤ M) (hb : ‖γ b‖ ≤ M)
    (bound : ∀ z, ‖z‖ ≤ M → |F z|+|G z| ≤ L) :
    orientation γ a b*(∫ t in a..b, arcFlux F G γ t) ≤ L*(2*r) := by
  have chord : |∫ t in b..b+1, arcFlux F G (bridge γ a b) t| ≤ L*(2*r) := by
    rw [← Real.norm_eq_abs]
    have e : ‖γ a-γ b‖ ≤ 2*r := by
      rw [← dist_eq_norm]
      linarith only [dist_triangle_right (γ a) (γ b) p,h.left,h.right]
    have u : |(γ a-γ b).re| ≤ 2*r := (Complex.abs_re_le_norm _).trans e
    have v : |(γ a-γ b).im| ≤ 2*r := (Complex.abs_im_le_norm _).trans e
    have z := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := b) (b := b+1) (C := L*(2*r)) (f := arcFlux F G (bridge γ a b)) (by
      intro t ht
      rw [uIoc_of_le (lt_add_one b).le] at ht
      have w := bound _ (bridge_norm ha hb (show t ∈ Icc b (b+1) from ⟨ht.1.le,ht.2⟩))
      rw [Real.norm_eq_abs,arcFlux,bridge_deriv]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul]
      linarith only [mul_le_mul_of_nonneg_left v (abs_nonneg (F (bridge γ a b t))),
        mul_le_mul_of_nonneg_left u (abs_nonneg (G (bridge γ a b t))),
        mul_le_mul_of_nonneg_right w (by linarith [h.pos] : 0 ≤ 2*r)])
    simpa using z
  have e := h.split cg cf cg' neg
  obtain ⟨l,u⟩ := abs_le.mp chord
  rcases h.orient cg with sg|sg <;> rw [sg] at e ⊢ <;> linarith only [e,l,u]

set_option format.width 200 in
#print axioms Excursion.arc_bound
end
end GlobalEnvZ.Crossing.Net.SlowCore

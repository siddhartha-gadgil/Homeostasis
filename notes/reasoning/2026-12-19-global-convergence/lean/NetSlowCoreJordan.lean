import NetSlowCoreGreen
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section

open TauCeti
open scoped Interval

theorem no_jordan {X : Type*} [TopologicalSpace X] {S : Set X}
    {z : X → ℂ} {f g : X → ℝ} {A B : ℝ} (hs : IsCompact S)
    (hz : Continuous z) (hf : Continuous f) (hg : Continuous g)
    (xord : ∀ x ∈ S, ∀ y ∈ S, (z x).im = (z y).im → (z x).re ≤ (z y).re →
      f y-f x ≤ A*((z y).re-(z x).re))
    (yord : ∀ x ∈ S, ∀ y ∈ S, (z x).re = (z y).re → (z x).im ≤ (z y).im →
      g y-g x ≤ B*((z y).im-(z x).im))
    (strict : A+B < 0)
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (path : ∀ t ∈ uIcc a b, ∃ x ∈ S, γ t = z x ∧ (deriv γ t).re = f x ∧ (deriv γ t).im = g x)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) : False := by
  let D := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  have pos : 0 < volume.real D :=
    (hγ.isJordanCurve_image_uIcc hab hclosed hinj).measureReal_filledHull_sdiff_pos volume
  obtain ⟨x,hx,_⟩ := path a left_mem_uIcc
  have ns : S.Nonempty := ⟨x,hx⟩
  obtain ⟨w,_,mx⟩ := hs.exists_isMaxOn ns (hf.abs.add hg.abs).continuousOn
  let M := |f w|+|g w|+1
  have pm : 0 < M := by unfold M; positivity
  have L : 0 < |b-a| := abs_pos.mpr (sub_ne_zero.mpr hab.ne')
  let q := -(A+B)
  have pq : 0 < q := neg_pos.mpr strict
  let ε := volume.real D*q/(2*M*|b-a|)
  have pe : 0 < ε := by unfold ε; positivity
  obtain ⟨F,cF,dF,pF⟩ := slope_approx (d := (1:ℂ)) hs ns hz hf
    Complex.reCLM.contDiff Complex.imCLM.contDiff
    (by intro u t; simp) (by intro u t; simp) xord pe
  obtain ⟨G,cG,dG,pG⟩ := slope_approx (d := Complex.I) hs ns hz hg
    Complex.imCLM.contDiff Complex.reCLM.contDiff
    (by intro u t; simp) (by intro u t; simp) yord pe
  have bound := flux_floor (q := q) hab hγ hclosed hinj cF cG (by
    intro z
    rw [show -q = A+B by unfold q; ring]
    exact add_le_add (dF z) (dG z))
  have h : |∫ t in a..b, F (γ t)*(deriv γ t).im-G (γ t)*(deriv γ t).re| ≤ ε*M*|b-a| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    obtain ⟨y,hy,eq,r,i⟩ := path t (uIoc_subset_uIcc ht)
    rw [Real.norm_eq_abs,eq,r,i,
      show F (z y)*g y-G (z y)*f y = (F (z y)-f y)*g y-(G (z y)-g y)*f y by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    have m : |f y|+|g y| ≤ |f w|+|g w| := mx hy
    unfold M
    linarith only [mul_le_mul_of_nonneg_right (pF y hy).le (abs_nonneg (g y)),
      mul_le_mul_of_nonneg_right (pG y hy).le (abs_nonneg (f y)),mul_le_mul_of_nonneg_left m pe.le,pe]
  have e : ε*(2*M*|b-a|) = volume.real D*q := div_mul_cancel₀ _ (by positivity)
  have z := bound.trans h
  change volume.real D*q ≤ _ at z
  linarith only [z,e,mul_pos pos pq]

#print axioms no_jordan
end
end GlobalEnvZ.Crossing.Net.SlowCore

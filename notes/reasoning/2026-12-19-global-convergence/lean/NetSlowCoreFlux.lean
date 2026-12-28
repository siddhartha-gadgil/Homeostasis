import NetSlowCoreBridge
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section

open TauCeti
open scoped Interval

theorem arc_flux {X : Type*} [TopologicalSpace X] {S : Set X}
    {z : X → ℂ} {f g : X → ℝ} {A B : ℝ} (hs : IsCompact S)
    (ns : S.Nonempty) (hz : Continuous z) (hf : Continuous f) (hg : Continuous g)
    (xord : ∀ x ∈ S, ∀ y ∈ S, (z x).im = (z y).im → (z x).re ≤ (z y).re →
      f y-f x ≤ A*((z y).re-(z x).re))
    (yord : ∀ x ∈ S, ∀ y ∈ S, (z x).re = (z y).re → (z x).im ≤ (z y).im →
      g y-g x ≤ B*((z y).im-(z x).im))
    (neg : A+B ≤ 0) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : ℝ → X, Continuous x → (∀ t, x t ∈ S) →
      ∀ γ : ℝ → ℂ, γ = z ∘ x → ContDiff ℝ 1 γ →
      ∀ {a b : ℝ} {p : ℂ} {r : ℝ}, Excursion γ a b p r →
      orientation γ a b*(∫ t in a..b, f (x t)*(deriv γ t).im-g (x t)*(deriv γ t).re) ≤ L*(2*r) := by
  obtain ⟨w,_,mx⟩ := hs.exists_isMaxOn ns hz.norm.continuousOn
  obtain ⟨N,hn,ap⟩ := bounded_slope (d := (1:ℂ)) hs ns hz hf
    Complex.reCLM.contDiff Complex.imCLM.contDiff
    (by intro u t; simp) (by intro u t; simp) xord
  obtain ⟨P,hp,bp⟩ := bounded_slope (d := Complex.I) hs ns hz hg
    Complex.imCLM.contDiff Complex.reCLM.contDiff
    (by intro u t; simp) (by intro u t; simp) yord
  let L := N+|A| *‖z w‖+(P+|B| *‖z w‖)
  refine ⟨L,by unfold L; positivity,?_⟩
  intro x cx xs γ eq cg a b p r h
  have cd := (contDiff_one_iff_deriv.mp cg).2
  have c₁ := Complex.continuous_re.comp cd
  have c₂ := Complex.continuous_im.comp cd
  obtain ⟨s,_,ms⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.lt.le)
    (c₁.abs.add c₂.abs).continuousOn
  let W := |(deriv γ s).re|+|(deriv γ s).im|+1
  have pw : 0 < W := by unfold W; positivity
  have m : ∀ t, ‖γ t‖ ≤ ‖z w‖ := by intro t; rw [eq]; exact mx (xs t)
  let H := fun t => f (x t)*(deriv γ t).im-g (x t)*(deriv γ t).re
  have ch : Continuous H := ((hf.comp cx).mul c₂).sub ((hg.comp cx).mul c₁)
  let I := orientation γ a b*(∫ t in a..b, H t)
  change I ≤ L*(2*r)
  by_contra! bad
  have pb := abs_pos.mpr (sub_ne_zero.mpr h.lt.ne')
  let ε := (I-L*(2*r))/(2*W*|b-a|)
  have pe : 0 < ε := div_pos (sub_pos.mpr bad) (by positivity)
  obtain ⟨F,cf,df,af,bf⟩ := ap ε pe
  obtain ⟨G,cg',dg,ag,bg⟩ := bp ε pe
  have u := h.arc_bound cg cf cg' (fun y => (add_le_add (df y) (dg y)).trans neg)
    (m a) (m b) (L := L) (by
      intro y hy
      apply (add_le_add (bf y) (bg y)).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm y).trans hy) (abs_nonneg _)))
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((Complex.abs_im_le_norm y).trans hy) (abs_nonneg _))))
  have cj : Continuous (arcFlux F G γ) :=
    ((cf.continuous.comp cg.continuous).mul c₂).sub ((cg'.continuous.comp cg.continuous).mul c₁)
  have err : |(∫ t in a..b, arcFlux F G γ t)-(∫ t in a..b, H t)| ≤ ε*W*|b-a| := by
    rw [← intervalIntegral.integral_sub (cj.intervalIntegrable _ _) (ch.intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' := uIoc_subset_uIcc ht
    rw [uIcc_of_le h.lt.le] at ht'
    have mm : |(deriv γ t).re|+|(deriv γ t).im| ≤ |(deriv γ s).re|+|(deriv γ s).im| := ms ht'
    rw [Real.norm_eq_abs,show arcFlux F G γ t-H t =
      (F (z (x t))-f (x t))*(deriv γ t).im-(G (z (x t))-g (x t))*(deriv γ t).re by
        unfold arcFlux H; rw [show γ t = z (x t) by rw [eq]; rfl]; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    unfold W
    linarith only [mul_le_mul_of_nonneg_right (af _ (xs t)) (abs_nonneg (deriv γ t).im),
      mul_le_mul_of_nonneg_right (ag _ (xs t)) (abs_nonneg (deriv γ t).re),
      mul_le_mul_of_nonneg_left mm pe.le,pe]
  have e : ε*(2*W*|b-a|) = I-L*(2*r) := div_mul_cancel₀ _ (by positivity)
  obtain ⟨l,v⟩ := abs_le.mp err
  unfold I at bad e
  rcases h.orient cg with sg|sg <;> rw [sg] at bad e u <;> linarith only [bad,e,u,l,v]

#print axioms arc_flux
end
end GlobalEnvZ.Crossing.Net.SlowCore

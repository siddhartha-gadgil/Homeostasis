import NetSlowCoreFlux
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section

open TauCeti
open scoped Interval

def action (γ : ℝ → ℂ) (t : ℝ) := (deriv γ t).re^2+(deriv γ t).im^2

theorem energy_bound {X : Type*} [TopologicalSpace X] {S : Set X}
    {z : X → ℂ} {f g : X → ℝ} {A B C : ℝ} (hs : IsCompact S)
    (ns : S.Nonempty) (hz : Continuous z) (hf : Continuous f) (hg : Continuous g)
    (xord : ∀ x ∈ S, ∀ y ∈ S, (z x).im = (z y).im → (z x).re ≤ (z y).re →
      f y-f x ≤ A*((z y).re-(z x).re))
    (yord : ∀ x ∈ S, ∀ y ∈ S, (z x).re = (z y).re → (z x).im ≤ (z y).im →
      g y-g x ≤ B*((z y).im-(z x).im))
    (xvar : ∀ x ∈ S, ∀ y ∈ S, (z x).im = (z y).im → (z x).re ≤ (z y).re →
      |g y-g x| ≤ C*((z y).re-(z x).re))
    (yvar : ∀ x ∈ S, ∀ y ∈ S, (z x).re = (z y).re → (z x).im ≤ (z y).im →
      |f y-f x| ≤ C*((z y).im-(z x).im))
    (strict : A+B < 0) (pc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ → X, Continuous x → (∀ t, x t ∈ S) →
      ∀ γ : ℝ → ℂ, γ = z ∘ x → ContDiff ℝ 1 γ →
      (∀ t, (deriv γ t).re = f (x t)) → (∀ t, (deriv γ t).im = g (x t)) →
      ∀ {a b : ℝ} {p : ℂ} {r : ℝ}, Excursion γ a b p r →
      (∫ t in a..b, action γ t) ≤ K*r := by
  let d := -(A+B)/(2*C)
  have pd : 0 < d := div_pos (neg_pos.mpr strict) (by positivity)
  have lim : A+d*C+(B+d*C) ≤ 0 := by
    have e : d*(2*C) = -(A+B) := div_mul_cancel₀ _ (by positivity)
    linarith
  have rot (s : ℝ) (sg : s = 1 ∨ s = -1) :
      ∃ L : ℝ, 0 < L ∧ ∀ x : ℝ → X, Continuous x → (∀ t, x t ∈ S) →
        ∀ γ : ℝ → ℂ, γ = z ∘ x → ContDiff ℝ 1 γ →
        (∀ t, (deriv γ t).re = f (x t)) → (∀ t, (deriv γ t).im = g (x t)) →
        ∀ {a b : ℝ} {p : ℂ} {r : ℝ}, Excursion γ a b p r → orientation γ a b = s →
        d*(∫ t in a..b, action γ t) ≤ L*(2*r) := by
    let F := fun x => f x+s*d*g x
    let G := fun x => g x-s*d*f x
    have cf : Continuous F := hf.add (continuous_const.mul hg)
    have cg : Continuous G := hg.sub (continuous_const.mul hf)
    obtain ⟨L,pl,bound⟩ := arc_flux hs ns hz cf cg (by
      intro x hx y hy e v
      have u := xord x hx y hy e v
      obtain ⟨l,h⟩ := abs_le.mp (xvar x hx y hy e v)
      unfold F
      rcases sg with rfl|rfl <;> linarith only [u,mul_le_mul_of_nonneg_left l pd.le,
        mul_le_mul_of_nonneg_left h pd.le]) (by
      intro x hx y hy e v
      have u := yord x hx y hy e v
      obtain ⟨l,h⟩ := abs_le.mp (yvar x hx y hy e v)
      unfold G
      rcases sg with rfl|rfl <;> linarith only [u,mul_le_mul_of_nonneg_left l pd.le,
        mul_le_mul_of_nonneg_left h pd.le]) lim
    refine ⟨L,pl,?_⟩
    intro x cx xs γ eq reg dx dy a b p r h o
    have z' := bound x cx xs γ eq reg h
    rw [o,← intervalIntegral.integral_const_mul] at z'
    rw [← intervalIntegral.integral_const_mul]
    apply le_trans (le_of_eq _) z'
    apply intervalIntegral.integral_congr
    intro t _
    unfold action F G
    simp only [dx,dy]
    rcases sg with rfl|rfl <;> ring
  obtain ⟨M,pm,u⟩ := rot 1 (Or.inl rfl)
  obtain ⟨N,pn,v⟩ := rot (-1) (Or.inr rfl)
  refine ⟨(M+N)*2/d,by positivity,?_⟩
  intro x cx xs γ eq reg dx dy a b p r h
  rw [div_mul_eq_mul_div,le_div_iff₀ pd]
  rcases h.orient reg with l|l
  · linarith only [u x cx xs γ eq reg dx dy h l,mul_pos pn h.pos]
  · linarith only [v x cx xs γ eq reg dx dy h l,mul_pos pm h.pos]

#print axioms energy_bound
end
end GlobalEnvZ.Crossing.Net.SlowCore

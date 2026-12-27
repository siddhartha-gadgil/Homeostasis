import NetSlowCoreGlue
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section

variable {X : Type*} [TopologicalSpace X] {S : Set X} {d : ℂ}
  {z : X → ℂ} {f : X → ℝ}

theorem down_approx (hs : IsCompact S) (ns : S.Nonempty) (hz : Continuous z)
    (hf : Continuous f)
    (pair : ∀ x ∈ S, ∀ y ∈ S, ∃ F, Down d F ∧ F (z x) = f x ∧ F (z y) = f y)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ F, Down d F ∧ ∀ x ∈ S, |F (z x)-f x| < ε := by
  have l : Continuous (fun x => f x-ε) := hf.sub continuous_const
  have u : Continuous (fun x => f x+ε) := hf.add continuous_const
  have a (x : X) (hx : x ∈ S) :
      ∃ F, Down d F ∧ f x-ε < F (z x) ∧ ∀ y ∈ S, F (z y) < f y+ε := by
    obtain ⟨G,hG,m,n⟩ := down_glue (d := -d) (isCompact_singleton (x := x))
      (singleton_nonempty x) hs hz u.neg l.neg (by
        intro y hy
        obtain ⟨F,hF,fx,fy⟩ := pair x hx y hy
        refine ⟨_,hF.flip,?_,?_⟩
        · change -(f y+ε) < -F (z y)
          rw [fy]; linarith
        rintro t (rfl : t = x)
        change -F (z t) < -(f t-ε)
        rw [fx]; linarith)
    refine ⟨fun t => -G t,by simpa using hG.flip,?_,?_⟩
    · have b : G (z x) < -(f x-ε) := n x rfl
      linarith only [b]
    intro y hy
    have b : -(f y+ε) < G (z y) := m y hy
    linarith only [b]
  obtain ⟨F,hF,m,n⟩ := down_glue hs ns hs hz l u a
  refine ⟨F,hF,fun x hx => abs_lt.mpr ?_⟩
  have p : f x-ε < F (z x) := m x hx
  have q : F (z x) < f x+ε := n x hx
  constructor <;> linarith only [p,q]

omit [TopologicalSpace X] in
theorem down_pair {r s : ℂ → ℝ} (hr : ContDiff ℝ 1 r) (hs : ContDiff ℝ 1 s)
    (ar : ∀ z : ℂ, ∀ t : ℝ, r (z+t • d) = r z+t)
    (as' : ∀ z : ℂ, ∀ t : ℝ, s (z+t • d) = s z)
    (ord : ∀ x ∈ S, ∀ y ∈ S, s (z x) = s (z y) → r (z x) ≤ r (z y) → f y ≤ f x)
    (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) :
    ∃ F, Down d F ∧ F (z x) = f x ∧ F (z y) = f y := by
  by_cases e : s (z x) = s (z y)
  · rcases lt_trichotomy (r (z x)) (r (z y)) with l|l|l
    · let a := (f y-f x)/(r (z y)-r (z x))
      have p : a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ord x hx y hy e l.le))
        (sub_nonneg.mpr l.le)
      refine ⟨fun u => f x+a*(r u-r (z x)),⟨by fun_prop,?_⟩,by simp,?_⟩
      · intro u t ht
        dsimp only; rw [ar]; linarith only [mul_nonpos_of_nonpos_of_nonneg p ht]
      dsimp only; rw [show a*(r (z y)-r (z x)) = f y-f x from div_mul_cancel₀ _ (sub_ne_zero.mpr l.ne')]
      ring
    · have eq := le_antisymm (ord x hx y hy e l.le) (ord y hy x hx e.symm l.ge)
      exact ⟨fun _ => f x,⟨contDiff_const,fun _ _ _ => le_rfl⟩,rfl,eq.symm⟩
    let a := (f x-f y)/(r (z x)-r (z y))
    have p : a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ord y hy x hx e.symm l.le))
      (sub_nonneg.mpr l.le)
    refine ⟨fun u => f y+a*(r u-r (z y)),⟨by fun_prop,?_⟩,?_,by simp⟩
    · intro u t ht
      dsimp only; rw [ar]; linarith only [mul_nonpos_of_nonpos_of_nonneg p ht]
    dsimp only; rw [show a*(r (z x)-r (z y)) = f x-f y from div_mul_cancel₀ _ (sub_ne_zero.mpr l.ne')]
    ring
  refine ⟨fun u => f y+(f x-f y)/(s (z x)-s (z y))*(s u-s (z y)),
    ⟨by fun_prop,?_⟩,?_,by simp⟩
  · intro u t ht; dsimp only; rw [as']
  dsimp only; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr e)]
  ring

#print axioms down_approx
#print axioms down_pair
end
end GlobalEnvZ.Crossing.Net.SlowCore

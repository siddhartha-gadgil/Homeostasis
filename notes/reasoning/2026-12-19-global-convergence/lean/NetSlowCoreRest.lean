import NetSlowCoreEnds
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open TauCeti
open scoped Interval
variable {γ : ℝ → ℂ} {a b r : ℝ} {p : ℂ}

variable {X : Type*} [TopologicalSpace X] {S : Set X}
    {z : X → ℂ} {x : ℝ → X} {y : X} {K M : ℝ}

theorem rest_coord (hs : IsCompact S) (hz : Continuous z) (emb : InjOn z S)
    (hy : y ∈ S) (xs : ∀ t, x t ∈ S) (eq : γ = z ∘ x)
    (cg : ContDiff ℝ 1 γ) (inj : Function.Injective γ)
    (pm : 0 < M) (speed : ∀ i j, i ≤ j → dist (γ j) (γ i) ≤ M*(j-i))
    (pk : 0 < K) (energy : Budget γ K) (visits : Repeats γ (z y))
    {q : ℝ → ℝ} {f : X → ℝ} (cf : Continuous f)
    (dq : ∀ t, HasDerivAt q (f (x t)) t)
    (bound : ∀ t, |q t| ≤ dist (γ t) (z y))
    (cost : ∀ t, f (x t)^2 ≤ action γ t) : f y ≤ 0 := by
  by_contra! pos
  let ρ := f y/2
  have pr : 0 < ρ := half_pos pos
  have closed := ((hs.inter_right (isClosed_le cf (continuous_const (y := ρ)))).image hz).isClosed
  have away : z y ∈ (z '' (S ∩ {w | f w ≤ ρ}))ᶜ := by
    rintro ⟨w,⟨hw,fw⟩,e⟩
    have u := emb hw hy e
    subst w
    exact (half_lt_self pos).not_ge fw
  obtain ⟨R,pR,near⟩ := Metric.isOpen_iff.mp closed.isOpen_compl _ away
  refine regular_no_return cg inj pm pR pr pk speed (fun h => energy h) dq bound ?_ visits
  intro t ht
  have l : ρ ≤ f (x t) := by
    by_contra! bad
    exact near (Metric.mem_ball.mpr ht) ⟨x t,⟨xs t,bad.le⟩,by rw [eq]; rfl⟩
  exact ⟨l,le_trans (by gcongr : ρ^2 ≤ f (x t)^2) (cost t)⟩

theorem rest_zero (hs : IsCompact S) (hz : Continuous z) (emb : InjOn z S)
    (hy : y ∈ S) (xs : ∀ t, x t ∈ S) (eq : γ = z ∘ x)
    (cg : ContDiff ℝ 1 γ) (inj : Function.Injective γ)
    (pm : 0 < M) (speed : ∀ i j, i ≤ j → dist (γ j) (γ i) ≤ M*(j-i))
    (pk : 0 < K) (energy : Budget γ K) (visits : Repeats γ (z y))
    {q : ℝ → ℝ} {f : X → ℝ} (cf : Continuous f)
    (dq : ∀ t, HasDerivAt q (f (x t)) t)
    (bound : ∀ t, |q t| ≤ dist (γ t) (z y))
    (cost : ∀ t, f (x t)^2 ≤ action γ t) : f y = 0 := by
  refine le_antisymm (rest_coord hs hz emb hy xs eq cg inj pm speed pk energy visits cf dq bound cost) ?_
  have h := rest_coord hs hz emb hy xs eq cg inj pm speed pk energy visits
    (f := fun w => -f w) (q := fun t => -q t) cf.neg (fun t => (dq t).neg)
    (fun t => by rw [abs_neg]; exact bound t) (fun t => by rw [neg_sq]; exact cost t)
  exact neg_nonpos.mp h

#print axioms rest_zero
end
end GlobalEnvZ.Crossing.Net.SlowCore

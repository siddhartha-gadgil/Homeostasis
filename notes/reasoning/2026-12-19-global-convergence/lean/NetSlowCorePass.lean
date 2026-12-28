import NetSlowCoreVisits
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open TauCeti
open scoped Interval
variable {γ : ℝ → ℂ} {a b r : ℝ} {p : ℂ}


theorem pass_cost (cg : ContDiff ℝ 1 γ) {M R ρ τ : ℝ} (pm : 0 < M)
    (pr : 0 < ρ) (pt : 0 < τ) (small : r+M*(2*τ) < R) (tiny : 2*r ≤ ρ*τ)
    (speed : ∀ i j, i ≤ j → dist (γ j) (γ i) ≤ M*(j-i))
    {q v : ℝ → ℝ} (dq : ∀ t, HasDerivAt q (v t) t)
    (bound : ∀ t, |q t| ≤ dist (γ t) p)
    (regular : ∀ t, dist (γ t) p < R → ρ ≤ v t ∧ ρ^2 ≤ action γ t)
    {s : ℝ} (visit : dist (γ s) p ≤ r) :
    (∀ t ∈ Icc (s+τ) (s+2*τ), r ≤ dist (γ t) p) ∧
    ρ^2*τ ≤ ∫ t in s+τ..s+2*τ, action γ t := by
  have near (t : ℝ) (l : s ≤ t) (u : t ≤ s+2*τ) : dist (γ t) p < R := by
    linarith only [dist_triangle (γ t) (γ s) p,speed s t l,visit,small,
      mul_le_mul_of_nonneg_left u pm.le]
  constructor
  · rintro t ⟨l,u⟩
    have lt : s < t := by linarith
    obtain ⟨w,⟨sw,wt⟩,ew⟩ := exists_hasDerivAt_eq_slope q v lt
      (continuous_iff_continuousAt.mpr (fun a => (dq a).continuousAt)).continuousOn (fun a _ => dq a)
    have low := (regular w (near w sw.le (wt.le.trans u))).1
    rw [ew,le_div_iff₀ (sub_pos.mpr lt)] at low
    linarith only [low,(abs_le.mp (bound s)).1,visit,(abs_le.mp (bound t)).2,tiny,
      mul_le_mul_of_nonneg_left l pr.le]
  have cd := (contDiff_one_iff_deriv.mp cg).2
  have c : Continuous (action γ) := ((Complex.continuous_re.comp cd).pow 2).add
    ((Complex.continuous_im.comp cd).pow 2)
  have l : s+τ ≤ s+2*τ := by linarith
  have h := intervalIntegral.integral_mono_on (μ := volume) l
    ((continuous_const (y := ρ^2)).intervalIntegrable _ _)
    (c.intervalIntegrable _ _) (fun t ht => (regular t (near t (by linarith [ht.1]) ht.2)).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  linarith only [h]

#print axioms pass_cost

theorem regular_no_return (cg : ContDiff ℝ 1 γ) (inj : Function.Injective γ)
    {M R ρ K : ℝ} (pm : 0 < M) (pR : 0 < R) (pr : 0 < ρ) (pk : 0 < K)
    (speed : ∀ i j, i ≤ j → dist (γ j) (γ i) ≤ M*(j-i))
    (energy : ∀ {i j r : ℝ}, Excursion γ i j p r →
      (∫ t in i..j, action γ t) ≤ K*r)
    {q v : ℝ → ℝ} (dq : ∀ t, HasDerivAt q (v t) t)
    (bound : ∀ t, |q t| ≤ dist (γ t) p)
    (regular : ∀ t, dist (γ t) p < R → ρ ≤ v t ∧ ρ^2 ≤ action γ t)
    (visits : ∀ r : ℝ, 0 < r → ∀ T : ℝ,
      ∃ s t, s+T ≤ t ∧ dist (γ s) p ≤ r ∧ dist (γ t) p ≤ r) : False := by
  let τ := R/(4*M)
  have pt : 0 < τ := by unfold τ; positivity
  have e : τ*(4*M) = R := div_mul_cancel₀ _ (by positivity)
  let u := min (R/2) (min (ρ*τ/2) (ρ^2*τ/K))
  have pu : 0 < u := by unfold u; positivity
  let w := u/2
  have pw : 0 < w := half_pos pu
  have uw : w < u := half_lt_self pu
  unfold u at uw
  rw [lt_min_iff,lt_min_iff] at uw
  obtain ⟨s,t,st,vs,vt⟩ := visits w pw (2*τ)
  obtain ⟨out,low⟩ := pass_cost cg pm pr pt (by linarith [uw.1] : w+M*(2*τ) < R)
    (by linarith [uw.2.1]) speed dq bound regular vs
  have ab : s+τ < s+2*τ := by linarith
  obtain ⟨i,j,ia,bj,h⟩ := between_visits cg.continuous inj pw (by linarith : s ≤ s+τ) ab st vs vt out
  have high := low.trans ((action_mono cg ia ab.le bj).trans (energy h))
  exact (lt_div_iff₀ pk |>.mp uw.2.2).not_ge (by rwa [mul_comm w])

#print axioms regular_no_return
end
end GlobalEnvZ.Crossing.Net.SlowCore

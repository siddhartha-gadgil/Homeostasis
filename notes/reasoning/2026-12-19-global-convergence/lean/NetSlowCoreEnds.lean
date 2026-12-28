import NetSlowCorePass
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open TauCeti
open scoped Interval
variable {γ : ℝ → ℂ} {a b r : ℝ} {p : ℂ}


def Repeats (γ : ℝ → ℂ) (p : ℂ) :=
  ∀ r : ℝ, 0 < r → ∀ T : ℝ, ∃ s t, s+T ≤ t ∧ dist (γ s) p ≤ r ∧ dist (γ t) p ≤ r

def Budget (γ : ℝ → ℂ) (K : ℝ) :=
  ∀ {i j r : ℝ} {p : ℂ}, Excursion γ i j p r → (∫ t in i..j, action γ t) ≤ K*r

theorem two_ends (cg : ContDiff ℝ 1 γ) (inj : Function.Injective γ)
    {K : ℝ} (pk : 0 < K) (energy : Budget γ K)
    (left : MapClusterPt p atBot γ) (right : MapClusterPt p atTop γ)
    (nz : ∀ t, γ t ≠ p → 0 < action γ t) : False := by
  obtain ⟨s,hs⟩ : ∃ s, γ s ≠ p := by
    by_contra! h
    exact zero_ne_one (inj ((h 0).trans (h 1).symm))
  have cd := (contDiff_one_iff_deriv.mp cg).2
  have c : Continuous (action γ) := ((Complex.continuous_re.comp cd).pow 2).add
    ((Complex.continuous_im.comp cd).pow 2)
  let D := dist (γ s) p/2
  let A := action γ s/2
  have pd : 0 < D := half_pos (dist_pos.mpr hs)
  have pa : 0 < A := half_pos (nz s hs)
  have n : ∀ᶠ t in 𝓝 s, D < dist (γ t) p ∧ A < action γ t :=
    ((cg.continuous.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (half_lt_self (dist_pos.mpr hs)))).and
      (c.continuousAt.eventually (lt_mem_nhds (half_lt_self (nz s hs))))
  obtain ⟨ε,pe,near⟩ := Metric.mem_nhds_iff.mp n
  let b := s+ε/2
  have sb : s < b := lt_add_of_pos_right _ (half_pos pe)
  have good (t : ℝ) (ht : t ∈ Icc s b) : D < dist (γ t) p ∧ A < action γ t := by
    apply near
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    unfold b at ht
    linarith [ht.2]
  let r := min D ((b-s)*A/K)/2
  have pr : 0 < r := half_pos (lt_min pd (div_pos (mul_pos (sub_pos.mpr sb) pa) pk))
  have lr : r < min D ((b-s)*A/K) := half_lt_self (lt_min pd (div_pos (mul_pos (sub_pos.mpr sb) pa) pk))
  obtain ⟨rd,ra⟩ := lt_min_iff.mp lr
  obtain ⟨u,us,hu⟩ := frequently_atBot.mp (left.frequently (Metric.ball_mem_nhds p pr)) s
  obtain ⟨v,bv,hv⟩ := frequently_atTop.mp (right.frequently (Metric.ball_mem_nhds p pr)) b
  obtain ⟨i,j,ia,bj,h⟩ := between_visits cg.continuous inj pr us sb bv (Metric.mem_ball.mp hu).le
    (Metric.mem_ball.mp hv).le (fun t ht => rd.le.trans (good t ht).1.le)
  have low := intervalIntegral.integral_mono_on (μ := volume) sb.le
    ((continuous_const (y := A)).intervalIntegrable _ _) (c.intervalIntegrable _ _)
    (fun t ht => (good t ht).2.le)
  rw [intervalIntegral.integral_const,smul_eq_mul] at low
  have high := low.trans ((action_mono cg ia sb.le bj).trans (energy h))
  exact (lt_div_iff₀ pk |>.mp ra).not_ge (by rwa [mul_comm r])

#print axioms two_ends
end
end GlobalEnvZ.Crossing.Net.SlowCore

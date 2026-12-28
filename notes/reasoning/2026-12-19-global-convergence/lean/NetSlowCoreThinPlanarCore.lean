import NetSlowCoreThinPlanarLimit
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


set_option maxHeartbeats 2600000 in
theorem planar_core (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 < m → speed k E R < δ → ¬ Cut.ClassGlobal k m E R →
      ∀ S, Core k m E R S → PlaneBound S (planarSlope P*speed k E R) ∧
        Topology.IsEmbedding (fun x : S => plane x) := by
  obtain ⟨δ,pδ,lin⟩ := linear_failure pp
  obtain ⟨ε,pε,rate⟩ := local_rate pp
  obtain ⟨mc,_,_,τ,pτ,lim⟩ := cone_limits pp
  obtain ⟨ts,qs,_,α,pα,lim'⟩ := planar_limits pp
  refine ⟨min (min δ ε) (min τ α),by positivity,?_⟩
  intro k m E R hk w o he hr pm s bad S hs
  simp only [lt_min_iff] at s
  obtain ⟨⟨a,b⟩,c,d⟩ := s
  let η := speed k E R
  have pe : 0 < η := speed_pos hk he hr
  have p := zero_lt_one.trans_le pp
  have lc := (local_slope pp).1
  have cb : 0 < coneBase P := by unfold coneBase; positivity
  have cap := (lin hk w o he hr pm a bad).2 S hs
  have y (z) (hz : z ∈ S) := (small_pool hk he pm w hs (lim _ pe c).1 cap hz).1
  have rr := rate hk w o he hr pm b bad S hs
  obtain ⟨qg,tb⟩ := lim' η pe d
  let t := planarScale P*η
  let q := planarRate P*η
  have pt := mul_pos ts pe
  have pq := mul_pos qs pe
  have gg : 2*P*(1/(2*P)) = 1 := mul_div_cancel₀ _ (by positivity : 2*P ≠ 0)
  have os : 8*t*k 10*coneBase P ≤ q := by
    unfold t q planarRate
    linarith only [mul_le_mul_of_nonneg_left o (mul_pos pt cb).le,mul_pos lc pe]
  have bb : 32*localSlope P*η ≤ q := by
    unfold q planarRate
    linarith only [mul_pos (mul_pos (mul_pos ts p) cb) pe]
  have pb : PlaneBound S (7*coneTop P*t) := by
    apply planar_graph hs pm.le pp pq pt
    intro u hu v hv
    have low : k 8*v 6 ≤ 2*P^4*(k 9+k 10) := by
      linarith only [setpoint_upper hk w,mul_le_mul_of_nonneg_left (y v hv) (hk 8).le]
    have small : k 8*u 0 ≤ (k 9+k 10)*t := by
      have l : mobile u ≤ mobileSlope P*η*Growth.Y k := cap u hu
      have n := hs.nonneg u hu
      unfold mobile at l
      have au : u 0 ≤ mobileSlope P*η*Growth.Y k := by linarith only [l,n 1,n 2,n 7]
      unfold t planarScale
      linarith only [mul_le_mul_of_nonneg_left au (hk 8).le,
        mul_le_mul_of_nonneg_left (setpoint_upper hk w) (mul_pos mc pe).le,
        mul_pos (mul_pos (mul_pos p lc) pe) (add_pos (hk 9) (hk 10))]
    have l : k 6+k 7+m+k 5*(u 4+v 3) ≤ 4*localSlope P*η := rr u hu v hv
    have np := mul_nonneg (hk 5).le (add_nonneg (hs.nonneg u hu 4) (hs.nonneg v hv 3))
    have j : k 7 ≤ 4*localSlope P*η := by linarith only [l,np,pm,hk 6]
    apply planar_forces hk w hs hu hv low small pq pt gg.le qg tb os
    · apply le_of_mul_le_mul_left _ (show 0 < 2*P by positivity)
      rw [← mul_assoc (2*P) (1/(2*P)),gg,one_mul]
      unfold t planarScale
      linarith only [mul_le_mul_of_nonneg_left j p.le,mul_pos (mul_pos mc (pow_pos p 4)) pe]
    · linarith only [bb,j]
    linarith only [l,bb,pm,hk 6,hk 7]
  refine ⟨?_,plane_embedding hs pb⟩
  unfold planarSlope
  rw [mul_assoc (7*coneTop P)]
  exact pb

#print axioms planar_core
end
end GlobalEnvZ.Crossing.Net.SlowCore

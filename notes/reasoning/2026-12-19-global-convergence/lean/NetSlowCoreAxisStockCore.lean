import NetSlowCoreAxisStockChoice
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


open Critical.Copy

set_option maxHeartbeats 2600000 in
theorem stock_core (pw : 1 ≤ W) :
    ∃ ε > 0, ∀ {k : Nine.Rates} {m E R Q : ℝ} {v : Species} {S : Set Species},
      (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      ¬ Cut.ClassGlobal k m E R → Growth.PositiveSteady k m E R v → envzCons v = ![E,R] →
      Core k m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W k z) → v ∈ S →
      (∀ z ∈ S, mobile z ≤ Q) → k 8*Q ≤ ε*(k 9+k 10) → S.Subsingleton := by
  have p := zero_lt_one.trans_le pw
  obtain ⟨s,ps,slow⟩ := uniform_slow_transfer pw
  obtain ⟨a,pa,axes⟩ := uniform_axes pw
  obtain ⟨T,_,l,pl,e,pe,time⟩ := time_uniform p (by positivity : 0 < 2/s)
  obtain ⟨q,pq,test⟩ := pair_uniform p pl
  let t := min (1/2) (min (q/2) (a/(2*W^4)))
  have pt : 0 < t := by unfold t; positivity
  have lt : t ≤ 1/2 := min_le_left _ _
  have tq : t ≤ q/2 := (min_le_right _ _).trans (min_le_left _ _)
  have ta : t ≤ a/(2*W^4) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨b,pb,exclude⟩ := interior_exclude p pt (by positivity : 0 < 2/s)
  obtain ⟨ε,pε,choice⟩ := stock_choice p ps pa pt pq pb
  refine ⟨ε,pε,?_⟩
  intro k m E R Q v S hk w o he hr hm hy bad hp tp hs hw hv cap dose
  have fast : s ≤ speed k E R := le_of_not_gt (fun h => bad (slow hk w o he hr hm hy h))
  have floor : a*(k 9+k 10) ≤ k 8*min E R :=
    le_of_not_gt (fun h => bad (axes hk w o he hr hm hy h))
  have j : s ≤ k 7 := fast.trans (min_le_left _ _)
  have pj := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) ps j
  have adp (z) (hz : z ∈ S) : z 0 ≤ Q := by
    have n := hs.nonneg z hz
    have c := cap z hz
    unfold mobile at c
    linarith only [c,n 1,n 2,n 7]
  have pQ := (hp.1 0).trans_le (adp v hv)
  obtain ⟨et,rt,upper,more⟩ := choice hk pQ floor dose hm
  have out (z) (hz : z ∈ S) := stock_output hk he hr hm hs cap hz w o ps fast et lt rt
  obtain ⟨H,big,small,g,scarce,input⟩ := more (out v hv).1
  have bounded (z) (hz : z ∈ S) := (adp z hz).trans big
  have y := Growth.Y_pos hk
  rcases le_or_gt ((1-t)*Growth.Y k) (v 6) with near|far
  · have contract : TimeContracts k l := by
      refine ⟨T,?_⟩
      intro X V h b i j
      exact (time hk w o pj h b i j).trans (by linarith only [pe])
    have trap (u) (hu : u ∈ S) : |u 6-Growth.Y k| ≤ q*Growth.Y k := by
      have r : v 4+v 5+v 6+v 7 = R := congrFun tp 1
      have nr : (1-t)*Growth.Y k ≤ R := by linarith only [near,r,hp.1 4,hp.1 5,hp.1 7]
      rw [abs_le]
      constructor
      · linarith only [(out u hu).2,mul_le_mul_of_nonneg_left nr (by linarith only [lt] : 0 ≤ 1-t),
          mul_nonneg (sq_nonneg t) y.le,mul_le_mul_of_nonneg_right tq y.le]
      · linarith only [stock_high hk he hm hs hw cap hu w o pt upper,
          mul_le_mul_of_nonneg_right tq y.le,mul_pos pt y]
    obtain ⟨b,ν,B,d,h,sp,sd⟩ := test (E := E) hk w o bounded small g trap
    exact pair_collapse hk he hr hm h hs contract sp sd hw
  have pos : 0 < m := by
    apply hm.lt_of_ne
    intro zero
    have h := (sensor_balance hk hp tp).2.2
    rw [← zero,zero_mul] at h
    have d : 0 < Growth.Y k-v 6 := by linarith only [far,mul_pos pt y]
    exact (mul_pos (mul_pos (Critical.coeff hk).2.2.2 (hp.1 0)) d).ne h
  let θ := v 6/Growth.Y k
  have ho : v 6 = θ*Growth.Y k := (div_mul_cancel₀ _ y.ne').symm
  have lo : t ≤ θ := (le_div_iff₀ y).mpr (stock_floor hk w pt lt ta
    (floor.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (hk 8).le)) (out v hv).2)
  have hi : t ≤ 1-θ := by
    apply le_of_mul_le_mul_right _ y
    linarith only [ho,far]
  have eq (z) (hz : z ∈ S) : z = v := by
    by_contra ne
    obtain ⟨c,M,st,x,hx,i,at0,flat⟩ := interior_extremum hk hm (pt.trans_le lo)
      (by linarith only [hi,pt]) v hp tp ho hs z hz ne
    exact exclude st pos bounded (pQ.trans_le big) w o lo hi pj g scarce input x hx i at0 flat
  exact fun u hu z hz => (eq u hu).trans (eq z hz).symm

#print axioms stock_core
end
end GlobalEnvZ.Crossing.Net.SlowCore

import NetSlowCoreThinLocalSlope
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


set_option maxHeartbeats 2400000 in
theorem local_rate (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 < m → speed k E R < δ → ¬ Cut.ClassGlobal k m E R →
      ∀ S, Core k m E R S → ∀ u ∈ S, ∀ v ∈ S,
        k 6+k 7+m+k 5*(u 4+v 3) ≤ 4*localSlope P*speed k E R := by
  obtain ⟨δ,pδ,lin⟩ := linear_failure pp
  obtain ⟨ε,pε,ex⟩ := local_exit pp
  obtain ⟨_,_,_,τ,pτ,lim⟩ := cone_limits pp
  obtain ⟨pl,al,bl,cl,dl⟩ := local_slope pp
  have p := zero_lt_one.trans_le pp
  have pc : 0 < freeCost P := by unfold freeCost spanCost carry; positivity
  refine ⟨min (min δ ε) (min τ (1/(localSlope P*freeCost P))),by positivity,?_⟩
  intro k m E R hk w o he hr pm s bad S hs u hu v hv
  simp only [lt_min_iff] at s
  obtain ⟨⟨a,b⟩,c,d⟩ := s
  obtain ⟨ml,cap⟩ := lin hk w o he hr pm a bad
  obtain ⟨xl,el,low⟩ := ex hk w o he hr pm b bad
  obtain ⟨V,hV,hi,z,hz,lo⟩ := low S hs u hu
  have pe := speed_pos hk he hr
  have pg := mul_pos pl pe
  have dc := driftCost_pos (show 1 ≤ 2*P by linarith)
  have y (i) (h : i ∈ V) := small_pool hk he pm w hV (lim _ pe c).1 (cap V hV) h
  have mob (i) (h : i ∈ V) := free_upper hk pm.le he hV h w (fun j hj => (y j hj).1)
  have x : k 6+k 7+m ≤ localSlope P*speed k E R/16 := by
    linarith only [ml,xl,pg,mul_le_mul_of_nonneg_right al pe.le]
  have e : k 5*E ≤ localSlope P*speed k E R/64 := by
    linarith only [el,mul_le_mul_of_nonneg_right bl pe.le]
  have loss : k 5*E*(2*P*freeCost P) ≤ localSlope P*speed k E R := by
    linarith only [mul_le_mul_of_nonneg_right el.le (by positivity : 0 ≤ 2*P*freeCost P),
      mul_le_mul_of_nonneg_right cl pe.le]
  have l : 0 < delayLimit P := by unfold delayLimit; positivity
  have margin : k 5*E*(1+3*P^5*delayLimit P) ≤ localSlope P*speed k E R/32 := by
    linarith only [mul_le_mul_of_nonneg_right el.le (by positivity : 0 ≤ 1+3*P^5*delayLimit P),
      mul_le_mul_of_nonneg_right dl pe.le]
  have bound := local_available hk pm he w o hV hz hi (fun i h => (y i h).2) mob pg
    (by linarith only [(lt_div_iff₀ (mul_pos pl pc)).mp d]) x e loss margin
    (by linarith only [lo,mul_le_mul_of_nonneg_right al pe.le,mul_pos dc pe])
  have n := hs.nonneg v hv
  have tv : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun (hs.totals v hv) 0
  have vv : v 3 ≤ E := by linarith only [tv,n 0,n 1,n 2,n 5,n 7]
  linarith only [bound,x,e,pg,mul_le_mul_of_nonneg_left vv (hk 5).le]

#print axioms local_rate
end
end GlobalEnvZ.Crossing.Net.SlowCore

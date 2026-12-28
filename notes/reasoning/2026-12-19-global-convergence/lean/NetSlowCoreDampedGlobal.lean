import NetSlowCoreDampedReserve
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



set_option maxHeartbeats 3000000 in
theorem large_reserve (pp : 1 ≤ P) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧
      ∀ {k : Nine.Rates} {m E R : ℝ} {v : Species},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      Growth.PositiveSteady k m E R v → envzCons v = ![E,R] →
      speed k E R ≤ δ → L*(k 9+k 10) ≤ k 8*v 0 → Cut.ClassGlobal k m E R := by
  have po := zero_lt_one.trans_le pp
  have pc : 0 < windowCost P := by unfold windowCost outputLimit delayLimit; positivity
  have pr : 0 < rateLimit P := by unfold rateLimit; positivity
  have py : 0 < outputLimit P := by unfold outputLimit; positivity
  let T := max (max P 2) (max ((1+P)*massLimit P) (2*(1+outputLimit P)*massLimit P))
  have pt : P ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have two : 2 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨δ,L,pδ,pl,run⟩ := damped_uniform pp pt two
  let g := 1+rateLimit P*P
  let F := 2*g+(1+(P*g+1)*P)*(P*g+2*P)
  have pg : 0 < g := by unfold g; positivity
  have pf : 0 < F := by unfold F; positivity
  refine ⟨min δ (min (1/F) (1/2/(windowCost P*(1+outputLimit P)))),max L (P^4),
    by positivity,by positivity,?_⟩
  intro k m E R v hk w o he hr hm hy hp tp slow big
  obtain ⟨sl,other⟩ := le_min_iff.mp slow
  obtain ⟨sf,sc⟩ := le_min_iff.mp other
  by_cases fast : 1 ≤ g*m
  · have pm : 0 < m := pos_of_mul_pos_right (zero_lt_one.trans_le fast) pg.le
    have ff : k 4 ≤ P*g*m := by linarith only [w.f,mul_le_mul_of_nonneg_left fast po.le]
    apply six_uniform hk he hr pm fast w.b w.ab w.cd ff
    change F*speed k E R ≤ 1
    rw [mul_comm]
    exact (le_div_iff₀ pf).mp sf
  have sm : m ≤ 1 := by
    unfold g at fast
    linarith only [fast,mul_nonneg hm (mul_pos pr po).le]
  have growth : m*rateLimit P*P ≤ 1 := by unfold g at fast; linarith only [fast,hm]
  have cap : windowCost P*speed k E R*(1+outputLimit P) ≤ 1/2 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < windowCost P*(1+outputLimit P))).mp sc]
  have n := add_pos (hk 9) (hk 10)
  have strong := (mul_le_mul_of_nonneg_right (le_max_left L (P^4)) n.le).trans big
  have ample := (mul_le_mul_of_nonneg_right (le_max_right L (P^4)) n.le).trans big
  apply Cut.class_global hk he hr hm hy
  intro S hs hw
  let S' := insert v S
  have hv : v ∈ S' := mem_insert _ _
  have hs' := core_with hs hp tp
  have hw' : m = 0 → ∀ z ∈ S', 0 < Critical.W k z := by
    intro e z hz
    rcases hz with rfl|hz
    · obtain ⟨_,ht,_,_⟩ := Critical.coeff hk
      have nv (i) := (hp.1 i).le
      exact lt_of_lt_of_le (by linarith only [hp.1 0,nv 1,nv 4,nv 5,nv 7,mul_nonneg ht.le (nv 2)])
        (Critical.lower hk _ nv).2
    exact hw e z hz
  obtain ⟨u,hu,mx⟩ := hs'.compact.exists_isMaxOn ⟨v,hv⟩
    (show Continuous mobile by unfold mobile; fun_prop).continuousOn
  obtain ⟨large,ky⟩ := damped_reserve hk w hp sm ample (show mobile v ≤ mobile u from mx hv)
  obtain ⟨_,_,q,stock'⟩ := uniform_active_pool hk he hr hm hs' hw' hp hv hu
    (fun _ ha => mx ha) rfl w large cap sm growth
  have lim : (1+P)*massLimit P ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have y := (ky q).trans (mul_le_mul_of_nonneg_right lim n.le)
  have mass (z) (hz : z ∈ S') : mag5 (z-v) ≤ T*v 0 := by
    have lim' : 2*(1+outputLimit P)*massLimit P ≤ T :=
      (le_max_right _ _).trans (le_max_right _ _)
    change mobile u ≤ massLimit P*v 0 at q
    linarith only [stock_mag (hs'.nonneg z hz) (fun i => (hp.1 i).le),stock' z hz,stock' v hv,
      mul_le_mul_of_nonneg_left q (add_pos zero_lt_one py).le,
      mul_le_mul_of_nonneg_right lim' (hp.1 0).le]
  have eq := run hk w o ⟨hm,sm⟩ hs' hp tp sl strong y mass
  exact fun a ha b hb => (eq a (mem_insert_of_mem v ha)).trans (eq b (mem_insert_of_mem v hb)).symm

#print axioms large_reserve

end
end GlobalEnvZ.Crossing.Net.SlowCore

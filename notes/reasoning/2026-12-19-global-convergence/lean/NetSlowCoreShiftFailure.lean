import NetSlowCoreShiftThin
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
theorem thin_failure (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      speed k E R < δ → ¬ Cut.ClassGlobal k m E R →
      ∀ S, Core k m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W k z) →
      ∀ z ∈ S, P*mobile z < Growth.Y k := by
  have po := zero_lt_one.trans_le pp
  have pc : 0 < windowCost P := by unfold windowCost outputLimit delayLimit; positivity
  have pr : 0 < rateLimit P := by unfold rateLimit; positivity
  have py : 0 < outputLimit P := by unfold outputLimit; positivity
  let D := P*(P+P^2)*P^2
  have dp : 0 < D := by unfold D; positivity
  let J := max P (D*P*massLimit P)
  have pj : P ≤ J := le_max_left _ _
  obtain ⟨δ,pδ,run⟩ := positive_reserve (pp.trans pj)
  let g := 1+rateLimit P*P
  let F := 2*g+(1+(P*g+1)*P)*(P*g+2*P)
  have pg : 0 < g := by unfold g; positivity
  have pf : 0 < F := by unfold F; positivity
  refine ⟨min δ (min (1/F) (1/2/(windowCost P*(1+outputLimit P)))),by positivity,?_⟩
  intro k m E R hk w o he hr hm hy slow fail S hs hw z hz
  by_contra! bad
  apply fail
  obtain ⟨v,hp,tp⟩ := positive_reference hk he hr hm hy
  obtain ⟨sl,other⟩ := lt_min_iff.mp slow
  obtain ⟨sf,sc⟩ := le_min_iff.mp other.le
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
  have large := bad.trans (mul_le_mul_of_nonneg_left
    (show mobile z ≤ mobile u from mx (mem_insert_of_mem v hz)) po.le)
  obtain ⟨_,_,q,_⟩ := uniform_active_pool hk he hr hm hs' hw' hp hv hu
    (fun _ ha => mx ha) rfl w large cap sm growth
  change mobile u ≤ massLimit P*v 0 at q
  apply run hk (wider_window hk w pj) (o.trans pj) he hr hm hy hp tp sl
  have j : D*P*massLimit P ≤ J := le_max_right _ _
  have r : k 9+k 10 ≤ D*(k 8*Growth.Y k) := setpoint_reverse hk w o
  have h8 := hk 8
  linarith only [r,mul_le_mul_of_nonneg_left large (mul_pos dp h8).le,
    mul_le_mul_of_nonneg_left q (mul_pos (mul_pos dp h8) po).le,
    mul_le_mul_of_nonneg_right j (mul_pos h8 (hp.1 0)).le]

#print axioms thin_failure

end
end GlobalEnvZ.Crossing.Net.SlowCore

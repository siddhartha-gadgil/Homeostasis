import NetSlowCoreShiftWindow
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
theorem middle_reserve (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {k : Nine.Rates} {m E R : ℝ} {v : Species},
      (∀ i, 0 < k i) → ExchangeWindow k P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      Growth.PositiveSteady k m E R v → envzCons v = ![E,R] →
      speed k E R < δ → k 9+k 10 ≤ P*(k 8*v 0) → k 8*v 0 ≤ P*(k 9+k 10) →
      Growth.Y k ≤ P*v 0 → Cut.ClassGlobal k m E R := by
  have po := zero_lt_one.trans_le pp
  have pc : 0 < windowCost P := by unfold windowCost outputLimit delayLimit; positivity
  have pr : 0 < rateLimit P := by unfold rateLimit; positivity
  have py : 0 < outputLimit P := by unfold outputLimit; positivity
  let D := (1+outputLimit P)*massLimit P
  have dp : 0 < D := by unfold D massLimit; positivity
  let B := 1+2*D
  have pb : 1 ≤ B := by unfold B; linarith
  have bp := zero_lt_one.trans_le pb
  have lt : B ≤ regularLimit P B := by
    unfold regularLimit
    linarith only [mul_le_mul_of_nonneg_right pp bp.le,po,pow_pos po 3,sq_nonneg P]
  obtain ⟨δ,pδ,run⟩ := regular_uniform (pb.trans lt)
  let g := 1+rateLimit P*P
  let F := 2*g+(1+(P*g+1)*P)*(P*g+2*P)
  have pg : 0 < g := by unfold g; positivity
  have pf : 0 < F := by unfold F; positivity
  refine ⟨min δ (min (1/(12*D*P)) (min (1/F) (1/2/(windowCost P*(1+outputLimit P))))),
    by positivity,?_⟩
  intro k m E R v hk w he hr hm hy hp tp slow lo hi base
  obtain ⟨sl,other⟩ := lt_min_iff.mp slow
  obtain ⟨sr,other'⟩ := le_min_iff.mp other.le
  obtain ⟨sf,sc⟩ := le_min_iff.mp other'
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
  have qv : v 0 ≤ mobile u := by
    have h : mobile v ≤ mobile u := mx hv
    unfold mobile at h ⊢
    linarith only [h,hp.1 1,hp.1 2,hp.1 7]
  have large := base.trans (mul_le_mul_of_nonneg_left qv po.le)
  obtain ⟨_,_,q,stock'⟩ := uniform_active_pool hk he hr hm hs' hw' hp hv hu
    (fun _ ha => mx ha) rfl w large cap sm growth
  change mobile u ≤ massLimit P*v 0 at q
  have stockD (z) (hz : z ∈ S') : stock z ≤ D*v 0 := by
    unfold D
    linarith only [stock' z hz,mul_le_mul_of_nonneg_left q (add_pos zero_lt_one py).le]
  have speedD : 12*speed k E R*D ≤ k 10 := by
    apply le_of_mul_le_mul_right _ po
    linarith only [w.oi,(le_div_iff₀ (by positivity : 0 < 12*D*P)).mp sr]
  have bound := regular_window hk w sm (hp.1 0) pb lo hi
  have sub : S'.Subsingleton := by
    apply run hk hm hs' hp hv bound _ sl
    intro z hz
    refine ⟨safe_range hk hm hs' hp hv stockD speedD hz,?_⟩
    have sz := stockD z hz
    have nz := hs'.nonneg z hz
    unfold stock mobile at sz
    have l : D ≤ regularLimit P B := by
      apply le_trans _ lt
      unfold B
      linarith only [dp]
    have zz : z 6 ≤ D*v 0 := by linarith only [sz,nz 0,nz 1,nz 2,nz 7]
    linarith only [mul_le_mul_of_nonneg_left zz (hk 8).le,
      mul_le_mul_of_nonneg_right l (mul_pos (hk 8) (hp.1 0)).le]
  exact fun _ ha _ hb => sub (mem_insert_of_mem v ha) (mem_insert_of_mem v hb)

#print axioms middle_reserve

end
end GlobalEnvZ.Crossing.Net.SlowCore

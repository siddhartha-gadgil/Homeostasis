import PaperMaximum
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

/-- The coefficients of the cumulative sensors are exactly those of adjustable_load. -/
theorem cumulative_weights (b g d f : ℝ) (u : Species) :
    loadX b g d f f u = d*(u 0+u 7)+g*(u 0+u 7+u 1)+b*mobile u+f*Cut.total u := by
  unfold loadX read mobile Cut.total
  ring

set_option maxHeartbeats 2400000 in
theorem direct_uniform (t1 : 1 ≤ T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : Nine.Rates} {m E R B : ℝ} {v : Species} {S : Set Species},
      (∀ i, 0 < k i) → 0 ≤ m → Core k m E R S →
      Growth.PositiveSteady k m E R v → v ∈ S → ScaleBounds k m T v →
      0 < B → B ≤ T → 90*B^2 ≤ T →
      (∀ u ∈ S, SafeRange v u B ∧ k 8*u 6 ≤ T*(k 8*v 0)) →
      speed k E R < δ → S.Subsingleton := by
  have pt := zero_lt_one.trans_le t1
  let e := 1/(8*T*(1+T+T^2))
  have pe : 0 < e := by unfold e; positivity
  have cost : e*(1+T+T^2) = 1/(8*T) := by unfold e; field_simp
  have ev : e*T ≤ 1/(8*T^2) := by
    have a : e*T^2 ≤ 1/(8*T) := by linarith only [cost,pe,mul_pos pt pe]
    field_simp at a ⊢
    linarith only [a]
  have em : e ≤ 1/T := by
    have a : 1/(8*T) ≤ 1/T := by gcongr; linarith
    linarith only [cost,a,mul_pos pe pt,mul_pos pe (sq_pos_of_pos pt)]
  let d := e/2
  have pd : 0 < d := half_pos pe
  refine ⟨Real.sqrt (e*d^2/((26*T)^2*(14*T))),by positivity,?_⟩
  intro k m E R B v S hk hm hs hp hv h pb bt big test slow
  have tv := hs.totals v hv
  have he : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tv 0
  have hr : v 4+v 5+v 6+v 7 = R := congrFun tv 1
  have n := hp.1
  have pos := speed_pos hk (E:=E) (R:=R) (by linarith only [he,n 0,n 1,n 2,n 3,n 5,n 7])
    (by linarith only [hr,n 4,n 5,n 6,n 7])
  have sl := (lt_div_iff₀ (by positivity : 0 < (26*T)^2*(14*T))).mp ((Real.lt_sqrt pos.le).mp slow)
  let D := (k 9+k 10)*T/k 8
  have h8 := hk 8
  have hn := add_pos (hk 9) (hk 10)
  have den : (k 9+k 10)/D/k 8 = 1/T := by unfold D; field_simp
  have pay : (k 9+k 10)/D/k 8 ≤ (v 0/3)^2/(10*(B*v 0)^2) := by
    rw [den]
    have pv := n 0
    field_simp
    linarith
  let ε := e/(k 8*v 0)
  have pa := mul_pos (hk 8) (n 0)
  have ep : 0 < ε := div_pos pe pa
  have eq : ε*(k 8*v 0) = e := div_mul_cancel₀ _ pa.ne'
  have lim : 1/T ≤ 1 := (div_le_iff₀ pt).mpr (by linarith)
  have et : ε ≤ T := by
    apply le_of_mul_le_mul_right _ pa
    exact eq.le.trans (em.trans (lim.trans h.inv))
  apply maximum_core hk hm hs hp hv pt pe pd pay (by linarith only [sl])
  intro u hu
  obtain ⟨box,y⟩ := test u hu
  have c : 1/(8*T) ≤ 1/T := by gcongr; linarith
  have c0 : 1/(8*T) ≤ 1/2 := by gcongr; linarith
  exact ⟨box.2.2,regular_work_bound hk (n 0) box h.inv h.oi h.c1 h.c2 ep.le et,
    regular_loss_bound hk hm pe ep.le eq (n 0).le (hs.nonneg u hu 6) y h.a
      (cost.le.trans c0) (em.trans h.b1) (em.trans h.b2) (cost.le.trans (c.trans den.ge)),
    direct_compare hk (n 0) t1 pe ev h bt (test v hv).1 box⟩

def directLimit (P B : ℝ) := 1+P+2*P^2+P^3+B*P+90*B^2

set_option maxHeartbeats 1800000 in
theorem direct_window (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P)
    (sm : m ≤ 1) (pa : 0 < v 0) (pb : 1 ≤ B)
    (lo : k 9+k 10 ≤ P*(k 8*v 0)) (o : k 10 ≤ P) :
    ScaleBounds k m (directLimit P B) v := by
  let T := directLimit P B
  have pp := zero_lt_one.trans_le w.unit
  have pt : 0 < T := by unfold T directLimit; have := zero_lt_one.trans_le pb; positivity
  have p3 := pow_pos pp 3
  have bp := mul_pos (zero_lt_one.trans_le pb) pp
  have mt : 1+P+2*P^2 ≤ T := by unfold T directLimit; linarith only [p3,bp,sq_nonneg B]
  have pt1 : P ≤ T := by linarith only [mt,sq_nonneg P]
  have pt2 : P^2 ≤ T := by linarith only [mt,sq_nonneg P,pp]
  have pt3 : P^3 ≤ T := by unfold T directLimit; linarith only [bp,pp,sq_nonneg P,sq_nonneg B]
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have pos := mul_pos h8 pa
  have inv : 1 ≤ P^2*(k 8*v 0) := by
    linarith only [w.oi,mul_le_mul_of_nonneg_left lo pp.le,mul_pos pp h9]
  have a : k 1/k 0 ≤ P := (div_le_iff₀ h0).mpr w.ba
  have d : k 3/k 2 ≤ P := (div_le_iff₀ h2).mpr w.dc
  have c : 1/k 2 ≤ P := (div_le_iff₀ h2).mpr w.c
  have f : 1/k 4 ≤ P := (div_le_iff₀ h4).mpr w.fi
  have la : 1/P ≤ k 1/k 0 := (div_le_div_iff₀ pp h0).mpr (by linarith only [w.ab])
  have ld : 1/P ≤ k 3/k 2 := (div_le_div_iff₀ pp h2).mpr (by linarith only [w.cd])
  constructor
  · exact inv.trans (mul_le_mul_of_nonneg_right pt2 pos.le)
  · exact w.oi.trans (mul_le_mul_of_nonneg_right pt1 h10.le)
  · rw [div_eq_mul_one_div (k 1/k 0)]
    exact (mul_le_mul a c (by positivity) pp.le).trans (by rw [← pow_two]; exact pt2)
  · rw [div_eq_mul_one_div _ (k 4)]
    exact (mul_le_mul (mul_le_mul a d (by positivity) pp.le) f (by positivity)
      (mul_pos pp pp).le).trans (by rw [← pow_two,← pow_succ]; exact pt3)
  · change _ ≤ T*_
    linarith only [sm,inv,lo,mul_le_mul_of_nonneg_right mt pos.le]
  · exact (one_div_le_one_div_of_le pp pt1).trans la
  · apply le_trans _ (mul_le_mul la ld (by positivity) (by positivity))
    rw [← pow_two,one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) pt2
  · exact (div_le_iff₀ h0).mpr (w.a.trans (mul_le_mul_of_nonneg_right pt1 h0.le))
  · apply le_trans (one_div_le_one_div_of_le (by positivity : 0 < P^3) pt3)
    have hh := mul_le_mul la ld (by positivity) (by positivity)
    have a : 1/P ≤ 1/k 4 := one_div_le_one_div_of_le h4 w.f
    rw [div_eq_mul_one_div _ (k 4)]
    convert mul_le_mul hh a (by positivity) (by positivity) using 1
    ring
  exact o.trans pt1

set_option maxHeartbeats 3000000 in
theorem direct_reserve (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {k : Nine.Rates} {m E R : ℝ} {v : Species},
      (∀ i, 0 < k i) → ExchangeWindow k P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      Growth.PositiveSteady k m E R v → envzCons v = ![E,R] →
      speed k E R < δ → k 9+k 10 ≤ P*(k 8*v 0) → k 10 ≤ P →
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
  have lt : B ≤ directLimit P B := by
    unfold directLimit
    linarith only [mul_le_mul_of_nonneg_right pp bp.le,po,pow_pos po 3,sq_nonneg P,sq_nonneg B]
  obtain ⟨δ,pδ,run⟩ := direct_uniform (pb.trans lt)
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
  have bound := direct_window hk w sm (hp.1 0) pb lo hi
  have sub : S'.Subsingleton := by
    apply run hk hm hs' hp hv bound bp lt (by unfold directLimit; linarith only [po,pow_pos po 3,sq_nonneg P,mul_pos bp po]) _ sl
    intro z hz
    refine ⟨safe_range hk hm hs' hp hv stockD speedD hz,?_⟩
    have sz := stockD z hz
    have nz := hs'.nonneg z hz
    unfold stock mobile at sz
    have l : D ≤ directLimit P B := by
      apply le_trans _ lt
      unfold B
      linarith only [dp]
    have zz : z 6 ≤ D*v 0 := by linarith only [sz,nz 0,nz 1,nz 2,nz 7]
    linarith only [mul_le_mul_of_nonneg_left zz (hk 8).le,
      mul_le_mul_of_nonneg_right l (mul_pos (hk 8) (hp.1 0)).le]
  exact fun _ ha _ hb => sub (mem_insert_of_mem v ha) (mem_insert_of_mem v hb)

#print axioms direct_reserve

end
end GlobalEnvZ.Crossing.Net.SlowCore

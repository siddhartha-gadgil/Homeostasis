import NetSlowCoreDampedBox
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
theorem damped_uniform (pp : 1 ≤ P) (pt : P ≤ T) (two : 2 ≤ T) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧
      ∀ {k : Nine.Rates} {m E R : ℝ} {S : Set Species} {v : Species},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P → m ∈ Icc (0:ℝ) 1 →
      Core k m E R S → Growth.PositiveSteady k m E R v → envzCons v = ![E,R] →
      speed k E R ≤ δ → L*(k 9+k 10) ≤ k 8*v 0 → k 8*v 6 ≤ T*(k 9+k 10) →
      (∀ z ∈ S, mag5 (z-v) ≤ T*v 0) → ∀ u ∈ S, u = v := by
  have po := zero_lt_one.trans_le pp
  have tpos := po.trans_le pt
  let l := min ((1/T)^3) (1/(8*(1+2*P)))
  have pl : 0 < l := by unfold l; positivity
  have small : 7*(1+2*P)*l < 1 := by
    have b : l ≤ 1/(8*(1+2*P)) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 8*(1+2*P))).mp b,
      mul_pos (by positivity : 0 < 1+2*P) pl]
  obtain ⟨ε,pe,one,gap⟩ := shape_gap pl (T^3)
  let C := P+1+T
  have pc : 0 < C := by unfold C; positivity
  let d := ε/(2+C)
  have pd : 0 < d := by unfold d; positivity
  have sd : d ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2+C)).mpr (by linarith)
  have dc : (2+C)*d = ε := mul_div_cancel₀ _ (by positivity)
  let L := max (3/d^2) (4*C/ε)
  refine ⟨min ε (ε/(2*P)),L,by positivity,by unfold L; positivity,?_⟩
  intro k m E R S v hk w o hm hs hp tp slow supply y mass u hu
  have b := add_pos (hk 9) (hk 10)
  have s1 := slow.trans (min_le_left _ _)
  have sl : speed k E R ≤ k 10*ε/2 := by
    apply (slow.trans (min_le_right _ _)).trans
    rw [div_le_iff₀ (by positivity : 0 < 2*P)]
    linarith only [mul_le_mul_of_nonneg_left w.oi pe.le]
  have cost : ε+k 9+k 8*v 6 ≤ C*(k 9+k 10) := by
    unfold C
    linarith only [one,w.oi,y,mul_pos po (hk 9),hk 10]
  have big : 3*(k 9+k 10) ≤ d^2*k 8*v 0 := by
    have eq := (div_le_iff₀ (sq_pos_of_pos pd)).mp (show 3/d^2 ≤ L from le_max_left _ _)
    linarith only [mul_le_mul_of_nonneg_right eq b.le,mul_le_mul_of_nonneg_left supply (sq_nonneg d)]
  have large : 4*(speed k E R+k 9+k 8*v 6) ≤ ε*(k 8*v 0) := by
    have eq := (div_le_iff₀ pe).mp (show 4*C/ε ≤ L from le_max_right _ _)
    linarith only [mul_le_mul_of_nonneg_right eq b.le,mul_le_mul_of_nonneg_left supply pe.le,s1,cost]
  obtain ⟨a,ha,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun z => mag5 (z-v)) by unfold mag5 size; fun_prop).continuousOn
  let M := mag5 (a-v)
  have bd (z) (hz : z ∈ S) : mag5 (z-v) ≤ M := mx hz
  have mn : M ≤ 0 := by
    by_contra! pm
    let p := min 2 (v 0/M)
    let s := p/k 10
    let r := d/(k 9+k 10)
    obtain ⟨box,low⟩ := damped_box hk w o pt two hm ⟨pd.le,sd⟩ pm
      (mass a ha) (p := p) rfl (s := s) rfl (r := r) rfl (show l ≤ (1/T)^3 from min_le_left _ _)
    exact damped_exclude hk hm.1 hs hp tp ha rfl bd pm pl po w.cd small pe gap pd sd dc.le
      big cost large s1 sl rfl (div_mul_cancel₀ _ b.ne') (div_mul_cancel₀ _ (hk 10).ne') box low
  have l0 := (bd u hu).trans mn
  have sp : 0 ≤ speed k E R := by
    have a : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tp 0
    have c : v 4+v 5+v 6+v 7 = R := congrFun tp 1
    exact (speed_pos (E := E) (R := R) hk (by linarith [hp.1 0,hp.1 1,hp.1 2,hp.1 3,hp.1 5,hp.1 7])
      (by linarith [hp.1 4,hp.1 5,hp.1 6,hp.1 7])).le
  have c := nonpos_of_mul_nonpos_right ((c_peak hk hm.1 hs hp tp bd hu).trans
    (mul_nonpos_of_nonneg_of_nonpos sp mn)) (hk 7)
  obtain ⟨h3,h4⟩ := pools (hs.totals u hu) tp
  unfold mag5 size at l0
  have az := vanish (v := fun i => |(u-v) i|) (fun _ => abs_nonneg _) h3 h4
    (by unfold AllCapture.total; linarith only [l0,c])
  ext i
  exact sub_eq_zero.mp (abs_eq_zero.mp (congrFun az i))

#print axioms damped_uniform

end
end GlobalEnvZ.Crossing.Net.SlowCore

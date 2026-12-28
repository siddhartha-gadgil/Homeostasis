import NetSlowCoreAxisRates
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


theorem axis_adp (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (w : ExchangeWindow k P)
    (hu : u ∈ S) (fl : ∀ z ∈ S, k 7*|(z-v) 5| ≤ L) (nl : 0 ≤ L) :
    ∃ H : ℝ, 0 ≤ H ∧ (∀ z ∈ S, |(z-v) 7| ≤ H) ∧
      (∃ z ∈ S, H = |(z-v) 7|) ∧ ∀ z ∈ S, |(z-v) 0| ≤ 2*H+spanCost P*L := by
  obtain ⟨r,_,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun z : Species => k 8*z 0*|(z-v) 6|) by fun_prop).continuousOn
  obtain ⟨q,n,b,h,_,a,c,f⟩ := attained_peaks hk hm hs hp hu fl
    (W := k 8*r 0*|(r-v) 6|) (fun _ hz => mx hz)
  have x := (cumulative_delay hk w q a c f nl).1
  refine ⟨q 0,n 0,fun z hz => b z hz 0,h,?_⟩
  intro z hz
  have l : |(z-v) 0+(z-v) 7| ≤ q 1 := b z hz 1
  have t : |(z-v) 7| ≤ q 0 := b z hz 0
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp l,abs_le.mp t,x]

theorem removal_track (hk : ∀ i, 0 < k i) (hs : Core k m E R S)
    (eb : b = clearance k m v) (fe : b*f = k 10*(k 8*v 0))
    (a : ∀ z ∈ S, |(z-v) 0| ≤ A) (cost : k 10*(k 8*R)*A ≤ b*ε) :
    Tracks k m E R S v 7 (k 10) f b ε := by
  intro z hz
  have e : k 10*vel k m E R z v 7+b*axisSignal 7 (k 10) f (z-v) =
      k 10*(k 8*z 6)*(z-v) 0 := by
    have r := removal_row k m E R z v
    change vel k m E R z v 7+clearance k m v*(z-v) 7 = _ at r
    rw [← eb] at r
    unfold axisSignal
    linear_combination k 10*r - Cut.total (z-v)*fe
  have p := mul_nonneg (hk 10).le (mul_nonneg (hk 8).le (hs.nonneg z hz 6))
  rw [e,abs_mul,abs_of_nonneg p]
  have c := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (regulator_cap hs hz).2 (hk 8).le) (hk 10).le
  exact (mul_le_mul c (a z hz) (abs_nonneg _) (p.trans c)).trans cost

set_option maxHeartbeats 1800000 in
theorem axis_removal (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (eb : b = clearance k m v) (pb : 0 < b) (pf : 0 < f) (fe : b*f = k 10*(k 8*v 0))
    (weak : k 8*R*(32+16*P*spanCost P) ≤ k 9+k 10)
    (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ M)
    (fl : ∀ z ∈ S, k 7*|(z-v) 5| ≤ 2*L) (nl : f*M ≤ L) :
    Tracks k m E R S v 7 (k 10) f b (L/8) := by
  have mn := (abs_nonneg _).trans (bu u hu)
  have pn := (mul_nonneg pf.le mn).trans nl
  have p := zero_lt_one.trans_le w.unit
  have sc : 0 < spanCost P := by unfold spanCost carry; positivity
  have pr := (hs.nonneg u hu 6).trans (regulator_cap hs hu).2
  have h8 := hk 8
  have cost : k 8*R*(32+16*P*spanCost P) ≤ b := by
    rw [eb]
    unfold clearance
    linarith only [weak,hm,mul_pos h8 (hp.1 0)]
  obtain ⟨H,hn,_,⟨z,hz,hit⟩,a⟩ := axis_adp hk hm hs hp w hu fl (by positivity)
  let W := max (k 10*H/2) L
  have wl : L ≤ W := le_max_right _ _
  have wh : k 10*H/2 ≤ W := le_max_left _ _
  have wn := pn.trans wl
  have bound : k 10*(k 8*R)*(2*H+spanCost P*(2*L)) ≤ b*(W/8) := by
    have t : k 10*(2*H+spanCost P*(2*L)) ≤ (4+2*P*spanCost P)*W := by
      linarith only [wh,mul_le_mul_of_nonneg_left (mul_le_mul o wl pn p.le) sc.le]
    linarith only [mul_le_mul_of_nonneg_left t (mul_nonneg h8.le pr),
      mul_le_mul_of_nonneg_right cost wn]
  have tr := removal_track hk hs eb fe a bound
  have h := filter_bound hs hp hz pb pf.le tr bu
  rw [abs_mul,abs_of_pos (hk 10),← hit] at h
  have eq : W = L := by
    apply le_antisymm _ wl
    rcases max_choice (k 10*H/2) L with e|e
    · change W = _ at e
      linarith only [e,h,nl,wn]
    exact e.le
  rwa [eq] at tr

#print axioms axis_adp
#print axioms axis_removal
end
end GlobalEnvZ.Crossing.Net.SlowCore

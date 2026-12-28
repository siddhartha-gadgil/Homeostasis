import NetSlowCoreAxisSensorExclude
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



theorem core_adp_cap (hs : Core k m E R S) (u : Species) (hu : u ∈ S) : u 0 ≤ E := by
  have n := hs.nonneg u hu
  have t : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (hs.totals u hu) 0
  linarith only [t,n 1,n 2,n 3,n 5,n 7]

theorem interior_stability (pw : 1 ≤ W) (pl : 0 < l) :
    ∃ ε > 0, ∀ {k : Nine.Rates} {m E R θ : ℝ} {v : Species},
      (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W →
      0 < E → 0 < R → 0 < m → Growth.PositiveSteady k m E R v → envzCons v = ![E,R] →
      v 6 = θ*Growth.Y k → l ≤ θ → l ≤ 1-θ →
      k 8*E < ε*(k 9+k 10) → Cut.ClassGlobal k m E R := by
  have p := zero_lt_one.trans_le pw
  obtain ⟨δ,pδ,slow⟩ := uniform_slow_transfer pw
  obtain ⟨e,pe,exclude⟩ := interior_exclude p pl (by positivity : 0 < 2/δ)
  have pi := interior_limit_pos p pl
  let ε := min (e/interiorLimit W l) (l/32)
  have le : ε*interiorLimit W l ≤ e := (le_div_iff₀ pi).mp (min_le_left _ _)
  have ls : ε ≤ l/32 := min_le_right _ _
  refine ⟨ε,by unfold ε; positivity,?_⟩
  intro k m E R θ v hk w o he hr hm hp tp ho lo hi dose
  by_contra fail
  have hy : m = 0 → Growth.Y k < R := fun z => (hm.ne' z).elim
  have j : δ ≤ k 7 := (le_of_not_gt (fun h => fail (slow hk w o he hr hm.le hy h))).trans
    (min_le_left _ _)
  have pj := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) pδ j
  have g := center_failure hk hm.le he hr w o fail
  have d := add_pos (hk 9) (hk 10)
  have b : k 8*E*interiorLimit W l ≤ e*(k 9+k 10) := by
    linarith only [mul_lt_mul_of_pos_right dose pi,mul_le_mul_of_nonneg_right le d.le]
  have a : 32*k 8*E ≤ l*(k 9+k 10) := by
    linarith only [dose,mul_le_mul_of_nonneg_right ls d.le]
  apply fail
  apply Cut.class_global hk he hr hm.le hy
  intro S hs _
  have eq (z) (hz : z ∈ S) : z = v := by
    by_contra ne
    obtain ⟨c,M,st,x,hx,i,at0,flat⟩ := interior_extremum hk hm.le (pl.trans_le lo)
      (by linarith only [hi,pl]) v hp tp ho hs z hz ne
    exact exclude st hm (core_adp_cap hs) he w o lo hi pj g b a x hx i at0 flat
  exact fun u hu z hz => (eq u hu).trans (eq z hz).symm

#print axioms interior_stability
end
end GlobalEnvZ.Crossing.Net.SlowCore

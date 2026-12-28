import NetSlowCoreAxisSensorCap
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


open Critical.Copy Critical.Copy.Center
variable {θ : ℝ}
variable {ι : ℝ}
variable {ν : ℝ}

def sensorSlope (W l : ℝ) := logCeil W/logFloor W l+1

set_option maxHeartbeats 3000000 in
theorem InteriorData.recover (st : InteriorData k m E R θ c M v S)
    (w : ExchangeWindow k W) (o : k 10 ≤ W) (pl : 0 < l) (lo : l ≤ θ) (hi : l ≤ 1-θ)
    (pe : 0 < ε) (le : ε ≤ 1) (et : ε ≤ t) (pa : 0 < a) (ha : a ≤ 1/4)
    (box : Center.Box k θ ε S (Center.deficit k θ c v) (Center.speed k θ c m E R))
    (s : SensorMargin k v ν (a*sensorSlope W l))
    (cap : ∀ u ∈ S, u 0 ≤ Q) (scarce : 32*k 8*Q ≤ l*(k 9+k 10))
    (near : ∀ z ∈ S, interiorMean W θ ε c k v z ≤ t*Real.exp (sensorCap W l/a) →
      |c*mobile (z-v)| ≤ ν/4)
    (hu : u ∈ S) (sm : interiorMean W θ ε c k v u ≤ t) : c*(u-v) 7 ≤ 1/2 := by
  let p := k 1*Sensor.ratio k/k 10
  let r := k 1/k 0
  let b := k 2*Critical.τ k/(k 3+k 4)
  let F := Center.deficit k θ c v
  let G := Center.speed k θ c m E R
  let D := interiorMean W θ ε c k v
  let Y := fun z => logMean (logCeil W) θ p r b 0 (G z)
  obtain ⟨sc,load⟩ := log_window st.pos w o pl lo st.high.le
  have bh z (hz : z ∈ S) : F z 4 ≤ 2*θ := (st.range hz 4).2
  have pos z (hz : z ∈ S) : 0 ≤ D z :=
    (sc.mean pe le (box.bound z hz) (bh z hz)).1.le
  have pt := pe.trans_le et
  refine sensor_barrier (D := D) (d := Y) (B := sensorCap W l) (C := sensorSlope W l)
    (f := fun z => sensorRows ν c (z-v)) (g := fun z => sensorRows ν c (velocity k m E R z))
    pa ha pt box.compact ?_ ?_ ?_ pos (fun z hz => st.cap w pl hi s.pv hz) ?_ ?_ u hu sm 0
  · have cf (i : Fin 4) : Continuous (fun z => logRead θ ε (F z) i) := by
      have cont : ∀ j, Continuous (fun z => F z j) := box.cont
      fin_cases i <;> norm_num [logRead] <;> fun_prop
    exact (Continuous.div_const (continuous_finsetSum _ (fun j _ =>
      continuous_const.mul (cf j))) _).continuousOn
  · intro i
    apply Continuous.continuousOn
    fin_cases i <;> norm_num [sensorRows] <;> fun_prop
  · intro z hz
    obtain ⟨y,hy,mem,dy⟩ := st.core.lift z hz
    have dr := (dy 0).sub_const v
    rw [hy] at dr
    refine ⟨y,hy,mem,?_,sensor_path ν c dr⟩
    have e (i) : HasDerivAt (fun t => F (y t) i) (G z i) 0 :=
      ((Center.deriv k θ i dr).const_mul c).const_sub _
    exact (log_path (X := fun t => F (y t)) ε θ p r b (logCeil W) e).1
  · intro z hz
    have pw := zero_lt_one.trans_le w.unit
    have pb : 0 < logBase W := by unfold logBase; positivity
    have pp : 0 < logCeil W := pw.trans_le (le_max_left _ _)
    have pc := log_floor_pos pw pl
    have slope := (sc.slope load pe le (box.bound z hz) (bh z hz) (box.approx z hz)).1
    have n := mul_nonneg (by positivity : 0 ≤ logBase W*(1/W)/(12*logCeil W))
      (box.bound z hz 0).1
    have q : 0 < logCeil W/logFloor W l*t := by positivity
    unfold sensorSlope
    change _ ≤ Y z
    have sl : _ - (logCeil W/logFloor W l)*D z - ε ≤ Y z := slope
    linarith only [sl,n,q,et,pos z hz]
  intro z hz h
  exact sensor_drift st.pos st.growth st.steady s (st.core.nonneg z hz 0)
    (st.input pl hi cap scarce hz) (near z hz h)

#print axioms InteriorData.recover
end
end GlobalEnvZ.Crossing.Net.SlowCore

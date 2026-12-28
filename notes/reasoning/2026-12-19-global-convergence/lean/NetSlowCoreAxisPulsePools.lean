import NetSlowCoreAxisPulseFlux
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



def pulseCost (k : Nine.Rates) (m : ℝ) :=
  (k 4+k 10)*(1+exchangeGain k m)+2*m

set_option maxHeartbeats 2000000 in
theorem pulse_inputs (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (bx : ∀ z ∈ S, |mobile (z-v)| ≤ M) (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ M)
    (hu : u ∈ S) :
    |k 4*(u-v) 2-m*(u-v) 3| ≤ pulseCost k m*M ∧
    |k 10*(u-v) 7-m*(u-v) 4| ≤ pulseCost k m*M := by
  have f := add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) hm
  have bt (z) (hz : z ∈ S) : |(z-v) 2| ≤ exchangeGain k m*M := by
    unfold exchangeGain
    rw [div_mul_eq_mul_div,le_div_iff₀ f,mul_comm]
    exact sensor_peak hk hm hs hp bx bu hz
  have mid (z) (hz : z ∈ S) := sensor_mid hk hm hs hp bx bu bt hz
  have qn := (abs_nonneg _).trans (bt u hu)
  have h := bound_complex hk hm hs hp hu mid (fun i hi => (bu i hi).trans
    (le_add_of_nonneg_right qn))
  have c := (pool_transfer hk hm hs hp tp bx bu hu).1
  have mn := (abs_nonneg _).trans c
  have a : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (hs.totals u hu) 0
  have b : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tp 0
  have r : u 4+u 5+u 6+u 7 = R := congrFun (hs.totals u hu) 1
  have s : v 4+v 5+v 6+v 7 = R := congrFun tp 1
  have p : |(u-v) 3| ≤ 2*M := by
    have z := bx u hu
    simp only [mobile,Pi.sub_apply] at z c ⊢
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp z,abs_le.mp c,a,b]
  have g : |(u-v) 4| ≤ 2*M := by
    have z := bu u hu
    simp only [Cut.total,Pi.sub_apply] at z c ⊢
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp z,abs_le.mp c,r,s]
  unfold pulseCost
  constructor
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (hk 4),abs_of_nonneg hm]
    linarith only [mul_le_mul_of_nonneg_left (bt u hu) (hk 4).le,
      mul_le_mul_of_nonneg_left p hm,mul_nonneg (hk 4).le mn,mul_nonneg (hk 10).le (add_nonneg mn qn)]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (hk 10),abs_of_nonneg hm]
  linarith only [mul_le_mul_of_nonneg_left h (hk 10).le,
    mul_le_mul_of_nonneg_left g hm,mul_nonneg (hk 4).le (add_nonneg mn qn)]

#print axioms pulse_inputs

end
end GlobalEnvZ.Crossing.Net.SlowCore

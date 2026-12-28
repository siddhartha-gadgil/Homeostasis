import NetSlowCoreAxisSensorDrift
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
variable (st : InteriorData k m E R θ c M v S)
include st

theorem InteriorData.margin (w : ExchangeWindow k W) (pv : 0 < ν) (small : ν ≤ 1)
    (h : 2*ν*W ≤ 1) (y : 2*ν*W^4 ≤ 1) (pd : 0 < d) (low : 16*d*W ≤ ν) :
    SensorMargin k v ν d := by
  have pw := zero_lt_one.trans_le w.unit
  have a := st.pos 9
  have b := st.pos 10
  have pk := st.pos 8
  have p := Growth.Y_pos st.pos
  have z : k 8*v 6 ≤ W^4*(k 9+k 10) := by
    rw [st.output]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left p.le st.high.le) pk.le).trans
      (setpoint_upper st.pos w)
  refine ⟨pv,small,pd,?_,?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ pw
    linarith only [low,small,w.oi,mul_pos pw a]
  · apply le_of_mul_le_mul_left _ pw
    linarith only [low,mul_le_mul_of_nonneg_right w.a pv.le]
  · apply le_of_mul_le_mul_left _ pw
    linarith only [low,small,w.fi]
  · linarith only [mul_le_mul_of_nonneg_right z pv.le,
      mul_le_mul_of_nonneg_right y (add_pos a b).le]
  linarith only [mul_le_mul_of_nonneg_left w.cd pv.le,mul_le_mul_of_nonneg_right h (st.pos 3).le]

theorem InteriorData.input (pl : 0 < l) (hi : l ≤ 1-θ)
    (scarce : 32*k 8*E ≤ l*(k 9+k 10)) (hu : u ∈ S) :
    k 8*u 0*(c*Cut.total (u-v)) ≤ (k 9+k 10)/16 := by
  have n := st.core.nonneg u hu
  have eq : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (st.core.totals u hu) 0
  have a : u 0 ≤ E := by linarith only [eq,n 1,n 2,n 3,n 5,n 7]
  have g := pl.trans_le hi
  have t : c*Cut.total (u-v) ≤ 2/l := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (st.pools hu).1 (abs_nonneg c)).trans
    rw [← mul_div_assoc,mul_left_comm,st.scale,mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) pl hi
  apply (mul_le_mul_of_nonneg_left t (mul_nonneg (st.pos 8).le (n 0))).trans
  rw [← mul_div_assoc,div_le_iff₀ pl]
  linarith only [scarce,mul_le_mul_of_nonneg_left a (st.pos 8).le]

#print axioms InteriorData.margin
#print axioms InteriorData.input
end
end GlobalEnvZ.Crossing.Net.SlowCore

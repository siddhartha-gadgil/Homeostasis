import NetSlowCoreAxisSensorMargin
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

def sensorCap (W l : ℝ) := (1+2*W)*2/l

theorem InteriorData.cap (st : InteriorData k m E R θ c M v S)
    (w : ExchangeWindow k W) (pl : 0 < l) (hi : l ≤ 1-θ) (pv : 0 < ν)
    (hu : u ∈ S) (i : Fin 3) : sensorRows ν c (u-v) i ≤ sensorCap W l := by
  let G := 2*M/(1-θ)
  have g := pl.trans_le hi
  have pm := st.size
  have pG : 0 < G := by unfold G; positivity
  have pw := zero_lt_one.trans_le w.unit
  have bx z hz : |mobile (z-v)| ≤ G := (st.pools hz).2
  have bu z hz : |Cut.total (z-v)| ≤ G := (st.pools hz).1
  have bt z (hz : z ∈ S) : |(z-v) 2| ≤ 2*W*G := by
    have r := sensor_peak st.pos st.growth st.core st.steady bx bu hz
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg (add_pos (st.pos 3) (st.pos 4)) st.growth)
    have t : k 2 ≤ W*(k 3+k 4+m) := by
      linarith only [w.cd,mul_pos pw (st.pos 4),mul_nonneg pw.le st.growth]
    linarith only [r,mul_le_mul_of_nonneg_right t pG.le]
  have mid z (hz : z ∈ S) := sensor_mid st.pos st.growth st.core st.steady bx bu bt hz
  have b := bound_complex st.pos st.growth st.core st.steady hu mid
    (fun z hz => (bu z hz).trans (le_add_of_nonneg_right (by positivity)))
  have aux (r : ℝ) (h : |r| ≤ G+2*W*G) : |c*r| ≤ sensorCap W l := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left h (abs_nonneg c)).trans
    have e : |c| *(G+2*W*G) = (1+2*W)*2/(1-θ) := by
      unfold G
      rw [eq_div_iff g.ne']
      field_simp
      linear_combination st.scale
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) pl hi
  fin_cases i <;> norm_num [sensorRows]
  · exact (le_abs_self _).trans (aux _ b)
  · have h := aux _ (mid u hu)
    apply (div_le_iff₀ (by positivity)).mpr
    exact ((le_abs_self _).trans h).trans
      (le_mul_of_one_le_right ((abs_nonneg _).trans h) (by linarith))
  exact (neg_le_abs _).trans (aux _ ((bt u hu).trans (le_add_of_nonneg_left pG.le)))

#print axioms InteriorData.cap
end
end GlobalEnvZ.Crossing.Net.SlowCore

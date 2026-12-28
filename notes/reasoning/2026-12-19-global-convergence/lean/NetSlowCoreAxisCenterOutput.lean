import NetSlowCoreAxisCenterPools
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

def centerCost (k : Nine.Rates) (m : ℝ) := 4+2*exchangeGain k m

theorem center_output (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R]) (hu : u ∈ S)
    (hw : t ≤ 1) (below : θ < 1) (mn : 0 ≤ M)
    (bd : ∀ z ∈ S, ∀ j, |row k θ (z-v) j| ≤ Center.weight t j*M) :
    (1-θ)*|(u-v) 6| ≤ centerCost k m*M := by
  let G := 2*M/(1-θ)
  have p := sub_pos.mpr below
  have cp (z) (hz : z ∈ S) := center_pools (z-v)
    (by rw [map_sub,hs.totals z hz,tp,sub_self]) hw below mn (bd z hz)
  have bx (z) (hz : z ∈ S) : |mobile (z-v)| ≤ G := (cp z hz).2
  have bu (z) (hz : z ∈ S) : |Cut.total (z-v)| ≤ G := (cp z hz).1
  have f := add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) hm
  have bt (z) (hz : z ∈ S) : |(z-v) 2| ≤ exchangeGain k m*G := by
    unfold exchangeGain
    rw [div_mul_eq_mul_div,le_div_iff₀ f,mul_comm]
    exact sensor_peak hk hm hs hp bx bu hz
  have mid (z) (hz : z ∈ S) := sensor_mid hk hm hs hp bx bu bt hz
  have e := bound_complex hk hm hs hp hu mid (fun i hi => (bu i hi).trans
    (le_add_of_nonneg_right ((abs_nonneg _).trans (bt u hu))))
  have h := bu u hu
  unfold Cut.total at h
  have a : |(u-v) 6| ≤ G+(G+exchangeGain k m*G) := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h,abs_le.mp e]
  apply (mul_le_mul_of_nonneg_left a p.le).trans
  unfold G centerCost
  field_simp
  linarith

#print axioms center_output

end
end GlobalEnvZ.Crossing.Net.SlowCore

import NetSlowCoreAxisPairFrame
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


open Critical.Copy
variable {ν δ : ℝ}

theorem PairFrame.drop (fr : PairFrame k p ν B M S) (h : PairTest k m E p ν B d S)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S) (hu : u ∈ S) (hv : v ∈ S)
    (i : Fin 3) (hit : sensorRows ν (1/B) (u-v) i = normScale k M p (u-v)) :
    sensorRows ν (1/B) (velocity k m E R u-velocity k m E R v) i <
      -(d*normScale k M p (u-v)) := by
  let r := normScale k M p (u-v)
  have b := fr.bound u hu v hv
  have pr : 0 < r := b.pos
  have pb := zero_lt_one.trans_le h.pb
  have n := hs.nonneg u hu
  have t : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (hs.totals u hu) 0
  have e : u 0 ≤ E := by linarith only [t,n 1,n 2,n 3,n 5,n 7]
  obtain ⟨z,a⟩ := b.pools h.sp (by rw [map_sub,hs.totals u hu,hs.totals v hv,sub_self])
  have c : 1/B/r = 1/(B*r) := by field_simp
  have l : (1/B/r)*Cut.total (u-v) ≤ 2 := by
    rw [c,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
    change |Cut.total (u-v)| ≤ 2*r at a
    linarith only [(abs_le.mp a).2,mul_le_mul_of_nonneg_right h.pb pr.le]
  have input : k 8*u 0*((1/B/r)*Cut.total (u-v)) ≤ (k 9+k 10)/16 := by
    linarith only [mul_le_mul_of_nonneg_left l (mul_nonneg (hk 8).le (n 0)),
      mul_le_mul_of_nonneg_left e (hk 8).le,h.low]
  have small : |1/B/r*mobile (u-v)| ≤ ν/4 := by
    rw [c,one_div,inv_mul_eq_div,abs_div,abs_of_pos (mul_pos pb pr),
      div_le_iff₀ (mul_pos pb pr)]
    change |mobile (u-v)| ≤ r at z
    linarith only [z,mul_le_mul_of_nonneg_right h.big pr.le]
  have eq : sensorRows ν (1/B/r) (u-v) i = 1 := by
    rw [sensor_rescale,hit,div_self pr.ne']
  have top j : sensorRows ν (1/B/r) (u-v) j ≤ sensorRows ν (1/B/r) (u-v) i := by
    rw [eq,sensor_rescale,div_le_iff₀ pr,one_mul]
    exact (le_abs_self _).trans (b.sensor j)
  have y := pair_drift (E := E) (R := R) hk hm (hs.nonneg v hv 6) (h.margin v hv) (n 0) input small i
    (by rw [eq]; norm_num) top
  rw [sensor_rescale,div_lt_iff₀ pr,neg_mul] at y
  exact y

#print axioms PairFrame.drop
end
end GlobalEnvZ.Crossing.Net.SlowCore

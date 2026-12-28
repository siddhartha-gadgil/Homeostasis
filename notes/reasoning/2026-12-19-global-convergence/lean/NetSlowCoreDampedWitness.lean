import NetSlowCoreDampedScale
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



set_option maxHeartbeats 1200000 in
theorem pool_witness (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S) (att : mag5 (u-v) = M)
    (pm : 0 < M) (pl : 0 < l) (pp : 0 < P) (ratio : k 2 ≤ P*k 3)
    (small : 7*(1+2*P)*l < 1) :
    ∃ z ∈ S, l ≤ max |mobile (point5 M (z-v))| |Cut.total (point5 M (z-v))| := by
  by_contra! bad
  have bx (z) (hz : z ∈ S) : |mobile (z-v)| ≤ l*M := by
    have a := (max_lt_iff.mp (bad z hz)).1.le
    rw [show mobile (point5 M (z-v)) = mobile (z-v)/M by simp [mobile,point5,add_div],
      abs_div,abs_of_pos pm] at a
    exact (div_le_iff₀ pm).mp a
  have bu (z) (hz : z ∈ S) : |(z-v) 6+(z-v) 7| ≤ l*M := by
    have a := (max_lt_iff.mp (bad z hz)).2.le
    rw [show Cut.total (point5 M (z-v)) = ((z-v) 6+(z-v) 7)/M by simp [Cut.total,point5,add_div],
      abs_div,abs_of_pos pm] at a
    exact (div_le_iff₀ pm).mp a
  let T := 2*P*(l*M)
  have tn : 0 ≤ T := by unfold T; positivity
  have bt (z) (hz : z ∈ S) : |(z-v) 2| ≤ T := by
    apply le_of_mul_le_mul_left _ (hk 3)
    unfold T
    linarith only [sensor_peak hk hm hs hp bx bu hz,
      mul_le_mul_of_nonneg_right ratio (mul_pos pl pm).le,
      mul_nonneg (add_pos_of_pos_of_nonneg (hk 4) hm).le (abs_nonneg ((z-v) 2))]
  have mid (z) (hz : z ∈ S) := sensor_mid hk hm hs hp bx bu bt hz
  have bh := bound_complex hk hm hs hp hu mid
    (fun z hz => (bu z hz).trans (le_add_of_nonneg_right tn))
  have x := abs_le.mp (mid u hu)
  have y := abs_le.mp (bu u hu)
  have a := abs_le.mp (bx u hu)
  unfold mobile at a
  have h := abs_le.mp bh
  have t := abs_le.mp (bt u hu)
  have b0 : |(u-v) 0| ≤ 2*(l*M+T) := by
    apply abs_le.mpr; constructor <;> linarith only [x.1,x.2,h.1,h.2]
  have b1 : |(u-v) 1| ≤ 2*(l*M+T) := by
    apply abs_le.mpr; constructor <;> linarith only [x.1,x.2,a.1,a.2,t.1,t.2]
  have b6 : |(u-v) 6| ≤ 2*l*M+T := by
    apply abs_le.mpr; constructor <;> linarith only [y.1,y.2,h.1,h.2]
  have b : M ≤ 7*(l*M+T) := by
    unfold mag5 size at att
    linarith only [att,b0,b1,b6,bh,bt u hu]
  unfold T at b
  linarith only [b,mul_lt_mul_of_pos_right small pm]

#print axioms pool_witness

end
end GlobalEnvZ.Crossing.Net.SlowCore

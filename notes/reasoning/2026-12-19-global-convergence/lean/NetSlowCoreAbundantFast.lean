import NetSlowCoreAbundantReduction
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



theorem fast_donor (hk : ∀ i, 0 < k i) (hr : 0 < R)
    (net : |netTransfer k u-netTransfer k v| ≤ G)
    (delivery : k 7*|(u-v) 5| ≤ G) :
    |(u-v) 3|+|(u-v) 5| ≤ transferLag k R*G+|captureError R u-captureError R v| := by
  have b := hk 5
  have i := hk 6
  have j := hk 7
  have eq : k 5*R*((u-v) 3+(captureError R u-captureError R v)) =
      netTransfer k u-netTransfer k v+k 6*(u-v) 5 := by
    simp only [Pi.sub_apply,captureError,netTransfer]
    field_simp
    ring
  have bound := (abs_add_le (netTransfer k u-netTransfer k v) (k 6*(u-v) 5))
  rw [← eq,abs_mul,abs_of_pos (mul_pos b hr),abs_mul,abs_of_pos i] at bound
  have h := abs_sub_le ((u-v) 3+(captureError R u-captureError R v)) 0
    (captureError R u-captureError R v)
  rw [add_sub_cancel_right,sub_zero,zero_sub,abs_neg] at h
  have d : k 5*R*|(u-v) 3| ≤ G+k 6*|(u-v) 5|+k 5*R*|captureError R u-captureError R v| := by
    linarith only [bound,net,mul_le_mul_of_nonneg_left h (mul_pos b hr).le]
  unfold transferLag
  field_simp
  linarith only [mul_le_mul_of_nonneg_left d j.le,
    mul_le_mul_of_nonneg_left delivery (add_pos (mul_pos b hr) i).le]

theorem fast_deviation (hk : ∀ i, 0 < k i) (hr : 0 < R) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (tp : envzCons v = ![E,R]) (bx : ∀ z ∈ S, |mobile (z-v)| ≤ M)
    (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ M) (hu : u ∈ S)
    (err : |captureError R u-captureError R v| ≤ ε*M) :
    |(u-v) 3|+|(u-v) 5| ≤ (transferLag k R*pulseCost k m+ε)*M := by
  obtain ⟨net,d,_⟩ := pulse_rate hk hm hs hp tp bx bu hu
  rw [abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg (hk 7) hm)] at d
  have j : k 7*|(u-v) 5| ≤ pulseCost k m*M := by
    linarith only [d,mul_nonneg hm (abs_nonneg ((u-v) 5))]
  linarith only [fast_donor hk hr net j,err]

#print axioms fast_donor
#print axioms fast_deviation
end
end GlobalEnvZ.Crossing.Net.SlowCore

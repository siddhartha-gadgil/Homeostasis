import NetSlowCoreAxisRelayGain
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



def relayCost (k : Nine.Rates) := 1+k 10*(delayZ k+delayT k)

set_option maxHeartbeats 2200000 in
theorem relay_return (hk : ∀ i, 0 < k i) (hs : Core k m E R S)
    (tp : envzCons v = ![E,R]) (hu : u ∈ S)
    (eq : vel k m E R u v 4 = 0)
    (bu : |Cut.total (u-v)| ≤ U) (bh : |(u-v) 7| ≤ H)
    (bt : |Cut.total (u-v)-mobile (u-v)| ≤ U+relayCost k*H) :
    (k 6+m+k 5*v 3+k 5*u 4)*(|(u-v) 4|-U)+(m+k 5*v 3)*U ≤
      (k 5*u 4*relayCost k+k 10)*H := by
  have a : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (hs.totals u hu) 0
  have b : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tp 0
  have r : u 4+u 5+u 6+u 7 = R := congrFun (hs.totals u hu) 1
  have s : v 4+v 5+v 6+v 7 = R := congrFun tp 1
  have e : (k 6+m+k 5*v 3+k 5*u 4)*(u-v) 4 =
      k 5*u 4*(mobile (u-v)-Cut.total (u-v))+k 6*(-Cut.total (u-v))+k 10*(u-v) 7 := by
    simp [vel,velocity,envz_field] at eq
    simp only [mobile,Cut.total,Pi.sub_apply]
    linear_combination -eq - k 5*u 4*(a-b) + (k 6+k 5*u 4)*(r-s)
  let c := sg ((u-v) 4)
  have h : c*(u-v) 7 ≤ H := (AllCapture.under _ _).trans bh
  have t : c*(mobile (u-v)-Cut.total (u-v)) ≤ U+relayCost k*H := by
    apply (AllCapture.under _ _).trans
    rwa [abs_sub_comm]
  have i : c*(-Cut.total (u-v)) ≤ U := by
    apply (AllCapture.under _ _).trans
    rwa [abs_neg]
  rw [← show c*(u-v) 4 = _ from AllCapture.hit _]
  linarith only [congrArg (fun x => c*x) e,mul_le_mul_of_nonneg_left h (hk 10).le,
    mul_le_mul_of_nonneg_left t (mul_nonneg (hk 5).le (hs.nonneg u hu 4)),
    mul_le_mul_of_nonneg_left i (hk 6).le]

#print axioms relay_return

end
end GlobalEnvZ.Crossing.Net.SlowCore

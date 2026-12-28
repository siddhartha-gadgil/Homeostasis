import NetSlowCoreThinPeak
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



set_option maxHeartbeats 2400000 in
theorem thin_rates (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (cap : ∀ z ∈ S, mobile z ≤ Q) (hu : u ∈ S) :
    let w := velocity k m E R u
    |Cut.total w| ≤ thinCost k m Q ∧ |w 5| ≤ thinCost k m Q ∧
    |w 4| ≤ thinCost k m Q ∧ |w 3| ≤ 2*thinCost k m Q ∧
    |mobile w| ≤ 2*thinCost k m Q := by
  intro w
  have n := hs.nonneg u hu
  have a : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (hs.totals u hu) 0
  have r : u 4+u 5+u 6+u 7 = R := congrFun (hs.totals u hu) 1
  have eq : Cut.total w = k 7*u 5-k 10*u 7-m*Cut.total u ∧
      w 5 = netTransfer k u-(k 7+m)*u 5 ∧
      w 4 = k 10*u 7+m*(Cut.total u+u 5)-netTransfer k u ∧
      w 3 = k 4*u 2-netTransfer k u-m*u 3 ∧
      mobile w = k 7*u 5+m*E-k 4*u 2-m*mobile u := by
    simp [w,velocity,envz_field,netTransfer,Cut.total,mobile]
    repeat' apply And.intro
    all_goals linarith only [congrArg (fun s => m*s) r]
  obtain ⟨eu,ec,er,ep,ez⟩ := eq
  rw [eu,ec,er,ep,ez]
  have j := thin_delivery hk hm hs cap hu
  obtain ⟨f,b⟩ := thin_inputs hk hm hs cap hu
  have ln := net_nonneg hk hm hs hu
  have lc := net_upper hk hm hs cap hu
  have s := thin_supply hk hm hs cap hu
  have un : 0 ≤ Cut.total u := add_nonneg (n 6) (n 7)
  have mn : 0 ≤ mobile u := by unfold mobile; linarith only [n 0,n 1,n 2,n 7]
  have le : mobile u+u 3 ≤ E := by unfold mobile; linarith only [a,n 5]
  have me : m*E ≤ thinCost k m Q := by
    unfold thinCost
    linarith only [s,mul_nonneg hm un,mul_nonneg (hk 10).le (mn.trans (cap u hu))]
  repeat' apply And.intro
  all_goals
    apply abs_le.mpr
    constructor <;> linarith only [j,f,b,ln,lc,me,mul_le_mul_of_nonneg_left le hm,
      mul_nonneg hm (n 3),mul_nonneg hm (n 5),mul_nonneg hm un,mul_nonneg hm mn,
      mul_nonneg (hk 4).le (n 2),mul_nonneg (hk 7).le (n 5),mul_nonneg (hk 10).le (n 7)]

#print axioms thin_rates

end
end GlobalEnvZ.Crossing.Net.SlowCore

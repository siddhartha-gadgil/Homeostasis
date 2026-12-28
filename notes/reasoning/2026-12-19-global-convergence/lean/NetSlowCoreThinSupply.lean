import NetSlowCoreShiftFailure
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



theorem mobile_parts (n : ∀ i, 0 ≤ u i) (cap : mobile u ≤ Q) :
    0 ≤ Q ∧ u 2 ≤ Q ∧ u 7 ≤ Q := by
  unfold mobile at cap
  constructor
  · linarith only [n 0,n 1,n 2,n 7,cap]
  constructor <;> linarith only [n 0,n 1,n 2,n 7,cap]

set_option maxHeartbeats 1200000 in
theorem thin_supply (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (cap : ∀ z ∈ S, mobile z ≤ Q) (hu : u ∈ S) :
    m*(E+Cut.total u) ≤ (k 4+m)*Q := by
  obtain ⟨z,hz,mx,eq⟩ := maximum hs hu (-1) 0 0 1 1
  have n := hs.nonneg z hz
  have t := (mobile_parts n (cap z hz)).2.1
  have g : m*(E+Cut.total z-mobile z) = k 4*z 2-k 10*z 7 := by
    simp [loadX,read,velocity,envz_field] at eq
    unfold Cut.total mobile
    linarith only [eq]
  have a : Cut.total u-mobile u ≤ Cut.total z-mobile z := by
    unfold loadX read at mx
    unfold Cut.total mobile
    linarith only [mx]
  linarith only [g,mul_le_mul_of_nonneg_left a hm,mul_le_mul_of_nonneg_left (cap u hu) hm,
    mul_le_mul_of_nonneg_left t (hk 4).le,mul_nonneg (hk 10).le (n 7)]

def thinCost (k : Nine.Rates) (m Q : ℝ) := (k 4+k 10+m)*Q

theorem thin_inputs (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (cap : ∀ z ∈ S, mobile z ≤ Q) (hu : u ∈ S) :
    k 4*u 2 ≤ thinCost k m Q ∧
    k 10*u 7+m*(Cut.total u+u 5) ≤ thinCost k m Q := by
  have n := hs.nonneg u hu
  obtain ⟨q,t,h⟩ := mobile_parts n (cap u hu)
  have a : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (hs.totals u hu) 0
  have c : u 5 ≤ E := by linarith only [a,n 0,n 1,n 2,n 3,n 7]
  unfold thinCost
  constructor
  · linarith only [mul_le_mul_of_nonneg_left t (hk 4).le,mul_nonneg (hk 10).le q,mul_nonneg hm q]
  linarith only [thin_supply hk hm hs cap hu,mul_le_mul_of_nonneg_left c hm,
    mul_le_mul_of_nonneg_left h (hk 10).le]

#print axioms thin_inputs

end
end GlobalEnvZ.Crossing.Net.SlowCore

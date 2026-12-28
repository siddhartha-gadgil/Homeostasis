import NetSlowCoreAbundantError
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



def transferLag (k : Nine.Rates) (R : ℝ) := (k 5*R+k 6+k 7)/(k 5*R*k 7)
def transferTime (k : Nine.Rates) (R : ℝ) := 1/(k 5*R+k 6+k 7)

theorem abundant_lag (hk : ∀ i, 0 < k i) (hr : 0 < R) (le : E ≤ R)
    (ps : 0 < s) (fast : s ≤ speed k E R) :
    0 < transferTime k R ∧ 4*transferTime k R ≤ transferLag k R ∧
    transferLag k R ≤ 3/s := by
  have b := hk 5
  have i := hk 6
  have j := hk 7
  unfold transferTime transferLag
  refine ⟨by positivity,?_,?_⟩
  · field_simp
    linarith only [sq_nonneg (k 5*R-k 7),sq_nonneg (k 6),
      mul_pos i (add_pos (mul_pos b hr) j)]
  have sj : s ≤ k 7 := fast.trans (min_le_left _ _)
  have sb := (le_div_iff₀ (add_pos i j)).mp (fast.trans (min_le_right _ _))
  field_simp
  linarith only [sb,mul_le_mul_of_nonneg_right le (mul_pos b j).le,
    mul_le_mul_of_nonneg_left sj (mul_pos b hr).le]

theorem abundant_filter (hk : ∀ i, 0 < k i) (hr : 0 < R) (u : Species) :
    transferLag k R*(k 7*u 5+transferTime k R*
      (k 7*velocity k m E R u 5+m*(k 7*u 5))) =
      u 3+u 5+captureError R u := by
  have b := hk 5
  have i := hk 6
  have j := hk 7
  simp [velocity,envz_field,transferLag,transferTime,captureError]
  field_simp
  ring

#print axioms abundant_lag
#print axioms abundant_filter
end
end GlobalEnvZ.Crossing.Net.SlowCore

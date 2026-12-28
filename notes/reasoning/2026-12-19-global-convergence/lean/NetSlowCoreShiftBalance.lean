import NetSlowCoreShiftOutput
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



def regularBase (k : Nine.Rates) (l : ℝ) (v z : Species) :=
  chain k z/weight3 k + regularStore k l v z/k 8

def regularWork (k : Nine.Rates) (l : ℝ) (v z : Species) :=
  response k z/weight3 k + regularFeed k l v z/k 8

def regularLoss (k : Nine.Rates) (B : ℝ) (z : Species) :=
  loss3 k z/weight3 k - (z 0)^2/2 + ((k 9+k 10)/B*(z 7)^2)/k 8

set_option maxHeartbeats 1800000 in
theorem regular_balance (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (pl : 0 < l)
    (la : 3*l ≤ v 0) (py : 0 ≤ v 6) (nu : 0 ≤ u 0)
    (box : OutputRange l B v (u-v))
    (dx : HasDerivAt x (vel k m E R u v) t) (hx : x t = u-v) :
    let z := u-v
    ∃ d, HasDerivAt (fun r => regularBase k l v (x r)) d t ∧
      d+regularLoss k B z ≤ regularWork k l v z*(k 7*z 5) := by
  intro z
  obtain ⟨d,dd,bd⟩ := regular_output hk hm pl la py nu box dx hx
  refine ⟨_,((chain_deriv dx hx).div_const (weight3 k)).add (dd.div_const (k 8)),?_⟩
  have pw : 0 < weight3 k := mul_pos (mul_pos (hk 0) (hk 2)) (hk 4)
  have q := div_le_div_of_nonneg_right bd (hk 8).le
  have e : k 8*z 0*z 7/k 8 = z 0*z 7 := by have := hk 8; field_simp
  have f : k 8*(z 0)^2/2/k 8 = (z 0)^2/2 := by have := hk 8; field_simp
  have g : weight3 k*z 0*z 7/weight3 k = z 0*z 7 := by field_simp
  have n := div_nonneg (mul_nonneg hm (chain_nn hk z)) pw.le
  unfold regularLoss regularWork
  unfold weight3 at g n ⊢
  dsimp only [z] at e f g n ⊢
  linear_combination q + 2*n - g + e + f

#print axioms regular_balance

end
end GlobalEnvZ.Crossing.Net.SlowCore

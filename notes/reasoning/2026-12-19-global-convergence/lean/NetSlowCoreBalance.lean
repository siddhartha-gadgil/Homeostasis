import NetSlowCoreCoupling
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

def weight3 (k : Nine.Rates) := k 0*k 2*k 4

def storage (k : Nine.Rates) (v z : Species) :=
  k 8*chain k z+weight3 k*outputStore k v z

def workFactor (k : Nine.Rates) (v z : Species) :=
  k 8*response k z+weight3 k*feed k v z

def dissipation (k : Nine.Rates) (v z : Species) :=
  k 8*loss3 k z+weight3 k*(k 9/(v 6+z 6)*(z 7)^2)

theorem storage_balance (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (ha : 0 ≤ v 0) (hp : 0 ≤ v 6)
    (hy : 0 < v 6+(u-v) 6) (hs : 0 < shifted v (u-v))
    (dx : HasDerivAt x (vel k m E R u v) t) (hx : x t = u-v) :
    let z := u-v
    ∃ d, HasDerivAt (fun r => storage k v (x r)) d t ∧
      d+dissipation k v z+2*m*k 8*chain k z ≤ workFactor k v z*(k 7*z 5) := by
  intro z
  obtain ⟨d,dd,bd⟩ := output_drift hk hm ha hp hy hs dx hx
  refine ⟨_,((chain_deriv dx hx).const_mul (k 8)).add (dd.const_mul (weight3 k)),?_⟩
  have pw := mul_pos (mul_pos (hk 0) (hk 2)) (hk 4)
  unfold dissipation workFactor weight3
  dsimp only [z]
  linarith only [mul_le_mul_of_nonneg_left bd pw.le]

#print axioms storage_balance

end
end GlobalEnvZ.Crossing.Net.SlowCore

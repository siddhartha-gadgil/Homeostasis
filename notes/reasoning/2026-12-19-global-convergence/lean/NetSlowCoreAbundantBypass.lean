import NetSlowCoreAbundantDonor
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



def donorPool (u : Species) := u 3+u 5

theorem transfer_bypass (k : Nine.Rates) (m E R : ℝ) (u : Species) :
    let d := velocity k m E R u
    d 1+donorPool d = k 0*u 0+(k 3+k 4)*u 2-(k 1+k 2+m)*u 1+
      m*(E-donorPool u) ∧
    Cut.total d+donorPool d = k 4*u 2-k 10*u 7-m*(Cut.total u+donorPool u) ∧
    d 0+d 7 = k 1*u 1-k 0*u 0-m*(u 0+u 7) ∧
    d 2 = k 2*u 1-(k 3+k 4+m)*u 2 := by
  simp [donorPool,Cut.total,velocity,envz_field]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

#print axioms transfer_bypass
end
end GlobalEnvZ.Crossing.Net.SlowCore

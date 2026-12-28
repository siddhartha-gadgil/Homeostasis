import NetSlowCoreAbundantPass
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



/-- A,B,C,D,F,ℓ,τ,σ,α,m,O in order, with σ=τJ and α=τbR. -/
def pooledRates (k : Nine.Rates) (m R : ℝ) : Fin 11 → ℝ :=
  ![k 0,k 1,k 2,k 3,k 4,transferLag k R,transferTime k R,
    transferTime k R*k 7,transferTime k R*(k 5*R),m,k 10]

def poolRead (q : Fin 11 → ℝ) (z : Species) : Fin 5 → ℝ :=
  ![z 0+z 7,z 2,Cut.total z+donorPool z,q 5*(donorPool z-q 7*z 5),q 6*z 5]

def poolDrive (q : Fin 11 → ℝ) (z : Species) (e : ℝ) : Fin 5 → ℝ :=
  ![q 1*z 1-q 0*z 0-q 9*(z 0+z 7),
    q 2*z 1-(q 3+q 4+q 9)*z 2,
    q 4*z 2-q 10*z 7-q 9*(Cut.total z+donorPool z),
    q 5*(q 4*z 2)-donorPool z-e-q 9*(q 5*(donorPool z-q 7*z 5)),
    q 8*(donorPool z+e)-z 5-q 9*(q 6*z 5)]

theorem pool_read_cont (i : Fin 5) :
    Continuous (fun p : (Fin 11 → ℝ) × Species => poolRead p.1 p.2 i) := by
  fin_cases i <;> simp [poolRead,donorPool,Cut.total] <;> fun_prop

theorem pool_drive_cont (i : Fin 5) :
    Continuous (fun p : (Fin 11 → ℝ) × Species × ℝ => poolDrive p.1 p.2.1 p.2.2 i) := by
  fin_cases i <;> simp [poolDrive,donorPool,Cut.total] <;> fun_prop

set_option maxHeartbeats 1800000 in
theorem pool_field (hk : ∀ i, 0 < k i) (hr : 0 < R) (z : Species) (i : Fin 5) :
    poolRead (pooledRates k m R) (velocity k m E R z) i =
    poolDrive (pooledRates k m R) z (captureError R z) i := by
  have b := hk 5
  have j := hk 7
  have a := hk 6
  have r := transfer_bypass k m E R z
  fin_cases i
  · exact r.2.2.1
  · exact r.2.2.2
  · exact r.2.1
  · have f := abundant_filter (E := E) (m := m) hk hr z
    have p : donorPool (velocity k m E R z) = k 4*z 2-k 7*z 5-m*donorPool z := by
      simp [donorPool,velocity,envz_field]
      ring
    simp [poolRead,poolDrive,pooledRates,p]
    unfold donorPool
    linarith only [f]
  simp [poolRead,poolDrive,pooledRates,donorPool,velocity,envz_field,captureError,transferTime]
  field_simp
  ring

#print axioms pool_read_cont
#print axioms pool_drive_cont
#print axioms pool_field
end
end GlobalEnvZ.Crossing.Net.SlowCore

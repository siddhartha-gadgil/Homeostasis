import NetSlowCoreAbundantRows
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



theorem pool_read_deriv {d : Species} (q : Fin 11 → ℝ) (dx : HasDerivAt x d t) (i : Fin 5) :
    HasDerivAt (fun s => poolRead q (x s) i) (poolRead q d i) t := by
  have a := hasDerivAt_pi.mp dx
  fin_cases i
  · exact (a 0).add (a 7)
  · exact a 2
  · exact ((a 6).add (a 7)).add ((a 3).add (a 5))
  · exact (((a 3).add (a 5)).sub ((a 5).const_mul (q 7))).const_mul (q 5)
  exact (a 5).const_mul (q 6)

def AbundantPath.params (p : AbundantPath P) := pooledRates p.rates p.growth p.regulator
def AbundantPath.residual (p : AbundantPath P) (s : ℝ) :=
  (captureError p.regulator (p.path s)-captureError p.regulator p.ref)/p.scale

theorem pool_read_scale (q : Fin 11 → ℝ) (z : Species) (M : ℝ) (i : Fin 5) :
    poolRead q (fun j => z j/M) i = poolRead q z i/M := by
  fin_cases i <;> simp [poolRead,donorPool,Cut.total] <;> ring

theorem pool_drive_scale (q : Fin 11 → ℝ) (u v : Species) (a b M : ℝ) (i : Fin 5) :
    poolDrive q (fun j => (u j-v j)/M) ((a-b)/M) i =
    (poolDrive q u a i-poolDrive q v b i)/M := by
  fin_cases i <;> simp [poolDrive,donorPool,Cut.total] <;> ring

theorem AbundantPath.row (p : AbundantPath P) (t : ℝ) (i : Fin 5) :
    HasDerivAt (fun s => poolRead p.params (p.deviation s) i)
      (poolDrive p.params (p.deviation t) (p.residual t) i) t := by
  let d := velocity p.rates p.growth p.sensor p.regulator (p.path t)
  have dx : HasDerivAt p.deviation (fun j => d j/p.scale) t :=
    hasDerivAt_pi.mpr (fun j => ((hasDerivAt_pi.mp (p.deriv t) j).sub_const (p.ref j)).div_const _)
  have f := pool_read_deriv p.params dx i
  rw [pool_read_scale] at f
  have z := pool_field (m := p.growth) (E := p.sensor) p.positive p.hr p.ref i
  rw [show velocity p.rates p.growth p.sensor p.regulator p.ref = 0 from funext p.steady.2] at z
  have zero : poolRead p.params 0 i = 0 := by
    fin_cases i <;> simp [poolRead,Cut.total,donorPool]
  change poolRead p.params 0 i = _ at z
  rw [zero] at z
  unfold params d at f
  rw [pool_field p.positive p.hr] at f
  unfold deviation residual params
  rw [pool_drive_scale,← z,sub_zero]
  exact f

#print axioms pool_read_deriv
#print axioms pool_read_scale
#print axioms pool_drive_scale
#print axioms AbundantPath.row
end
end GlobalEnvZ.Crossing.Net.SlowCore

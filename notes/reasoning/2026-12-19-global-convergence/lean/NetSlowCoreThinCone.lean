import NetSlowCoreThinLinear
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


def coneRow (w : ℝ) (z : Species) (i : Fin 5) : ℝ :=
  if i = 4 then w*z 5 else six z i.castSucc

def coneGap (r : Fin 5 → ℝ) (w t l : ℝ) (z : Species) (i : Fin 5) :=
  (coneRow w z i/r i)^2-(t*Cut.total z)^2-(l*z 5)^2

theorem cone_deriv {z : ℝ → Species} (dz : HasDerivAt z v 0)
    (w : ℝ) (i : Fin 5) :
    HasDerivAt (fun a => coneRow w (z a) i) (coneRow w v i) 0 := by
  have a (j : Fin 8) := hasDerivAt_pi.mp dz j
  fin_cases i
  · exact a 7
  · exact (a 0).add (a 7)
  · exact ((a 0).add (a 7)).add (a 1)
  · exact (((a 0).add (a 1)).add (a 2)).add (a 7)
  · exact (a 5).const_mul w

variable {weights : Fin 5 → ℝ} {ω : ℝ}

def ConeForces (r : Fin 5 → ℝ) (w t l m q : ℝ) (z v : Species) :=
  ∀ (D : ℝ), 0 < D → |t*Cut.total z| ≤ D → |l*z 5| ≤ D →
    (∀ i, |coneRow w z i| ≤ r i*D) →
    |t*(Cut.total v+m*Cut.total z)| ≤ q/4*D ∧ |l*(v 5+m*z 5)| ≤ q/4*D ∧
    ∀ i, |coneRow w z i| = r i*D →
      sg (coneRow w z i)*coneRow w v i + m*(r i*D) ≤ -q*(r i*D)

#print axioms cone_deriv
end
end GlobalEnvZ.Crossing.Net.SlowCore

import NetSlowCoreAbundantJetClosure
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


namespace FiniteBinding
variable {u : AbundantPath P} {v : Fin 11 → ℝ} {q : Fin 11 → ℝ} {f : Filter ℕ}
variable {p : ℕ → AbundantPath P}

namespace PhaseJet
variable {X : Species → Vector}

open Circuit
variable {U V : ℝ}

def factor (q : Fin 11 → ℝ) := q 0*q 2*q 4

def offset (q : Fin 11 → ℝ) :=
  q 1*(q 3+q 4)+q 0*(q 3+q 4+q 2)+factor q*q 5

def denom (q : Fin 11 → ℝ) := factor q+q 10*offset q

def remainder (q : Fin 11 → ℝ) (U V z t H j : ℝ) :=
  q 2*q 4*z+(q 1+q 2+q 0)*(q 4*t+(q 3+q 4)*H)+q 2*(q 0-q 3)*H+factor q*U*V*j

def tail (q : Fin 11 → ℝ) (U V : ℝ) (z : Species) :=
  remainder q U V (z 1) (z 2) (donorPool z) (exitFlux q z)

def lift (q : Fin 11 → ℝ) (U V : ℝ) (z : Species) :=
  (factor q*(z 6+z 7)-q 10*tail q U V z)/denom q

theorem denom_pos (pw : 1 ≤ P) (h : q ∈ rateBox P L) :
    0 < factor q ∧ 0 < denom q := by
  obtain ⟨pa,pb,pc,pd,pf,po⟩ := box_positive pw h
  have l := (h.1 5).1
  unfold denom offset factor
  constructor <;> positivity

open Reading in
theorem lift_reading (q : Fin 11 → ℝ) (U V : ℝ) : Reading q (lift q U V) := by
    have h : Reading q (tail q U V) :=
      (((free.scale (q 2*q 4)).add (((atp.scale (q 4)).add
        (donor.scale (q 3+q 4))).scale (q 1+q 2+q 0))).add
        (donor.scale (q 2*(q 0-q 3)))).add (arrival.scale (factor q*U*V))
    exact (((output.add bound).scale (factor q)).sub (h.scale (q 10))).divide (denom q)

set_option maxHeartbeats 2000000 in
theorem tail_balance {i j j₁ z₁ t₁ H₁ : ℝ} (l : Times q U V)
    (tot : a+z+t+H+h = 0)
    (free : z₁ = q 0*a-(q 1+q 2+q 9)*z+q 3*t+j)
    (atp : t₁ = q 2*z-(q 3+q 4+q 9)*t)
    (don : H₁ = q 4*t-q 9*H-j)
    (pool : H = U*i+V*j)
    (stage : V*j₁ = i-(1+q 9*V)*j) :
    remainder q U V z₁ t₁ H₁ j₁+q 9*remainder q U V z t H j =
      -factor q*h-offset q*j := by
  have link : U*V*j₁+q 9*U*V*j = H-q 5*j := by
    rw [← l.add,pool]
    linarith only [congrArg (fun y => U*y) stage]
  rw [free,atp,don]
  unfold remainder offset factor
  linear_combination q 0*q 2*q 4*tot + q 0*q 2*q 4*link

end PhaseJet
#print axioms PhaseJet.tail_balance
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

import NetSlowCoreAbundantFiniteWeights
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

namespace Circuit
variable {U V : ℝ}

variable (g : Gains q U V)

def scaled (b ρ : ℝ) (X : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![b+ρ*X 0,b+ρ*(X 1/g.z),b+ρ*(X 2/g.t),b+ρ*(X 3/g.i),b+ρ*(X 4/g.j)]

structure Rows (q : Fin 11 → ℝ) (U V : ℝ) (X Y : Fin 5 → ℝ) (d : ℝ) : Prop where
  port : d = q 0*X 0-(q 1+q 9)*X 1-q 9*X 2-q 9*U*X 3-q 9*V*X 4
  free : Y 1 = q 0*X 0-(q 1+q 2+q 9)*X 1+q 3*X 2+X 4
  atp : Y 2 = q 2*X 1-(q 3+q 4+q 9)*X 2
  first : U*Y 3 = q 4*X 2-(1+q 9*U)*X 3
  last : V*Y 4 = X 3-(1+q 9*V)*X 4

theorem free_gain :
    (q 1+q 2+q 9)*g.z = q 0+q 3*g.t+g.j := by
  linarith only [g.total,g.atp,g.first,g.last]

set_option maxHeartbeats 2000000 in
theorem routing {X Y : Fin 5 → ℝ} (row : Rows q U V X Y d) (b ρ : ℝ) (i : Fin 5) :
    outgoing (weights g) (scaled g b ρ X) i =
      (if i = 0 then ρ*d else 0) - capacity g i*scaled g 0 ρ Y i := by
  have z := g.pz
  have t := g.pt
  have j := g.pj
  have k := g.pi
  fin_cases i <;> simp [outgoing,weights,capacity,scaled,Fin.sum_univ_succ]
  · rw [row.port]
    have e := congrArg (fun r => ρ*X 0*r) g.total
    simp only [mul_assoc,mul_left_comm,mul_comm] at e
    field_simp
    linarith only [e]
  · rw [row.free]
    field_simp
    linarith only [congrArg (fun r => r*X 1*ρ) (free_gain g)]
  · rw [row.atp]
    field_simp
    linarith only [congrArg (fun r => r*X 2*ρ) g.atp]
  · field_simp
    linarith only [congrArg (fun r => r*X 3*ρ) g.first,congrArg (fun r => r*g.i*ρ) row.first]
  field_simp
  linarith only [congrArg (fun r => r*X 4*ρ) g.last,congrArg (fun r => r*g.j*ρ) row.last]

end Circuit
#print axioms Circuit.routing
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

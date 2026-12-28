import NetSlowCoreAbundantFiniteReference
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

def amount (v : Fin 11 → ℝ) (z : Species) : Species :=
  fun i => reference v i + v 10*z i

def mass (z : Species) := z 0+z 1+z 2+donorPool z+z 7

structure Absolute (P L E N : ℝ) (q : Fin 11 → ℝ) (x : ℝ → Species) : Prop where
  rates : q ∈ rateBox P L
  he : 0 < E
  hn : 0 ≤ N
  nonneg : ∀ t i, i ≠ 4 → 0 ≤ x t i
  totals : ∀ t, mass (x t) = E
  rows : poolEquations q x
  binding : ∀ t, HasDerivAt (fun r => x r 7)
    (x t 0*x t 6-(N+q 10+q 9)*x t 7) t

theorem amount_rows (h : System P L q v x)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0) :
    poolEquations q (fun t => amount v (x t)) := by
  intro t i
  convert ((h.rows t i).const_mul (v 10)).const_add (poolRead q (reference v) i) using 1
  · funext s
    fin_cases i <;> simp [amount,poolRead,donorPool,Cut.total] <;> ring
  have a := st i
  fin_cases i <;> simp [amount,poolDrive,donorPool,Cut.total] at a ⊢ <;> linarith only [a]

theorem System.absolute (h : System P L q v x)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0) :
    Absolute P L (mass (reference v)) (v 9) q (fun t => amount v (x t)) := by
  refine ⟨h.rates,?_,h.nonneg 9,?_,?_,amount_rows h st,?_⟩
  · simp [mass,donorPool,reference]
    linarith only [h.adp,h.nonneg 1,h.nonneg 2,h.nonneg 3,h.nonneg 5,h.nonneg 7]
  · intro t i hi
    have a := h.physical t i hi
    fin_cases i <;> exact a
  · intro t
    simp [mass,donorPool,amount]
    linarith only [congrArg (fun z => v 10*z) (h.totals t).1]
  intro t
  convert ((h.binding t).const_mul (v 10)).const_add (v 7) using 1
  · rfl
  simp [amount,reference,reaction]
  linarith only [h.product]

#print axioms System.absolute
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

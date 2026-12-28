import NetSlowCoreAbundantJetReduction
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

def gap (q : Fin 11 → ℝ) := Real.sqrt (q 5*(q 5-4*q 6))
def slow (q : Fin 11 → ℝ) := (q 5+gap q)/2
def fast (q : Fin 11 → ℝ) := (q 5-gap q)/2

theorem times (h : q ∈ rateBox P L) : Times q (slow q) (fast q) := by
  have a := (h.1 5).1
  have b := (h.1 6).1
  have k : 4*q 6 ≤ q 5 := h.2.2.2.2.2.2.2.1
  have p : 0 ≤ gap q := Real.sqrt_nonneg _
  have e : (gap q)^2 = q 5*(q 5-4*q 6) := Real.sq_sqrt (mul_nonneg a (sub_nonneg.mpr k))
  have le : gap q ≤ q 5 := by nlinarith [mul_nonneg a b]
  unfold slow fast
  constructor <;> linarith only [a,p,le,e]

def test (q : Fin 11 → ℝ) (N : ℝ) : Vector :=
  coefficients q (fun _ => N) (slow q) (fast q)

theorem test_eq (q v : Fin 11 → ℝ) :
    test q (v 9) = coefficients q v (slow q) (fast q) := rfl

variable {ι : Type*} [TopologicalSpace ι]
variable {α β : ι → ℝ} {u₁ u₂ : ι → Vector}

@[local fun_prop] theorem lin_cont (ha : Continuous α) (hb : Continuous β)
    (hc : Continuous u₁) (hd : Continuous u₂) :
    Continuous (fun i => lin (α i) (u₁ i) (β i) (u₂ i)) := by
  unfold lin
  fun_prop

@[local fun_prop] theorem shift_cont (hc : Continuous u₁) :
    Continuous (fun i => shift (u₁ i)) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [shift] <;> fun_prop

@[local fun_prop] theorem step_cont (ha : Continuous α) (hb : Continuous β)
    (hc : Continuous u₁) : Continuous (fun i => step (α i) (β i) (u₁ i)) := by
  unfold step
  fun_prop

theorem diagonal_cont (hc : Continuous u₁) (hd : Continuous u₂) :
    Continuous (fun i => diagonal (u₁ i) (u₂ i)) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [diagonal] <;> fun_prop

end PhaseJet
#print axioms PhaseJet.times
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

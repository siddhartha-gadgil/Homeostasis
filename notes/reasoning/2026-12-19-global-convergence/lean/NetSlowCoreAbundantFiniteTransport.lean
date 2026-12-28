import NetSlowCoreAbundantFiniteConvex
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

variable {ι : Type*} [Fintype ι]

def outgoing (w : ι → ι → ℝ) (u : ι → ℝ) (i : ι) :=
  ∑ j, w i j*(u i-u j)

theorem transport_row (η : ℝ) (w : ι → ι → ℝ) (u r : ι → ℝ)
    (pw : ∀ i j, 0 ≤ w i j) (pu : ∀ i, 0 < u i) (i : ι) :
    outgoing w (fun j => cost η (u j) (r j)) i ≤
      supply η (u i) (r i) (outgoing w u i) (outgoing w r i) := by
  have e : supply η (u i) (r i) (outgoing w u i) (outgoing w r i) =
      ∑ j, w i j*supply η (u i) (r i) (u i-u j) (r i-r j) := by
    unfold supply outgoing
    simp only [Finset.sum_mul,Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (tangent η _ _ (pu i) (pu j)) (pw i j)

theorem transport (η : ℝ) (w : ι → ι → ℝ) (u r : ι → ℝ)
    (pw : ∀ i j, 0 ≤ w i j) (pu : ∀ i, 0 < u i)
    (bal : ∀ i, ∑ j, w i j = ∑ j, w j i) :
    0 ≤ ∑ i, supply η (u i) (r i) (outgoing w u i) (outgoing w r i) := by
  have zero (z : ι → ℝ) : ∑ i, outgoing w z i = 0 := by
    unfold outgoing
    simp only [mul_sub,Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    conv => rhs; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul,← Finset.sum_mul,bal]
  rw [← zero (fun j => cost η (u j) (r j))]
  exact Finset.sum_le_sum fun i _ => transport_row η w u r pw pu i

#print axioms transport
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

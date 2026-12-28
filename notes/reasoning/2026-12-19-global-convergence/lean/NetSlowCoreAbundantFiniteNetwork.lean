import NetSlowCoreAbundantFiniteTransport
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

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem network (η : ℝ) (w : ι → ι → ℝ) (c : ι → ℝ) (o : ι)
    (u r : ι → ℝ → ℝ) (b : ι → ℝ)
    (pw : ∀ i j, 0 ≤ w i j) (pu : ∀ i, 0 < u i t)
    (bal : ∀ i, ∑ j, w i j = ∑ j, w j i)
    (du : ∀ i, HasDerivAt (u i) (r i t) t) (dr : ∀ i, HasDerivAt (r i) (b i) t)
    (flow : ∀ i, outgoing w (fun j => u j t) i =
      (if i = o then D else 0) - c i*r i t)
    (acc : ∀ i, outgoing w (fun j => r j t) i =
      (if i = o then G else 0) - c i*b i) :
    ∃ z ≤ supply η (u o t) (r o t) D G,
      HasDerivAt (fun s => ∑ i, c i*cost η (u i s) (r i s)) z t := by
  refine ⟨∑ i, c i*supply η (u i t) (r i t) (r i t) (b i),?_,?_⟩
  · have h := transport η w (fun j => u j t) (fun j => r j t) pw pu bal
    have e (i) : supply η (u i t) (r i t) (outgoing w (fun j => u j t) i)
        (outgoing w (fun j => r j t) i) =
        (if i = o then supply η (u o t) (r o t) D G else 0) -
          c i*supply η (u i t) (r i t) (r i t) (b i) := by
      rw [flow,acc]
      split
      · subst i; unfold supply; ring
      unfold supply; ring
    simp only [e,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
    exact sub_nonneg.mp h
  exact HasDerivAt.fun_sum fun i _ => (cost_deriv η (du i) (dr i) (pu i)).const_mul (c i)

#print axioms network
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

import NetSlowCoreAbundantFiniteContinuous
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

omit [DecidableEq ι] in
theorem power (w : ι → ι → ℝ) (u : ι → ℝ) (pw : ∀ i j, 0 ≤ w i j)
    (bal : ∀ i, ∑ j, w i j = ∑ j, w j i) :
    0 ≤ ∑ i, u i*outgoing w u i := by
  have zero (z : ι → ℝ) : ∑ i, outgoing w z i = 0 := by
    unfold outgoing
    simp only [mul_sub,Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    conv => rhs; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul,← Finset.sum_mul,bal]
  rw [← zero (fun j => (u j)^2/2)]
  apply Finset.sum_le_sum
  intro i _
  unfold outgoing
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  linarith only [mul_nonneg (pw i j) (sq_nonneg (u i-u j))]

theorem quadratic_network (w : ι → ι → ℝ) (c : ι → ℝ) (o : ι)
    (u : ι → ℝ → ℝ) (pw : ∀ i j, 0 ≤ w i j)
    (bal : ∀ i, ∑ j, w i j = ∑ j, w j i)
    (flow : ∀ i, HasDerivAt (fun s => c i*u i s)
      ((if i = o then D else 0)-outgoing w (fun j => u j t) i) t) :
    ∃ z ≤ u o t*D, HasDerivAt (fun s => ∑ i, c i*(u i s)^2/2) z t := by
  let d := fun i => (if i = o then D else 0)-outgoing w (fun j => u j t) i
  refine ⟨∑ i, u i t*d i,?_,HasDerivAt.fun_sum ?_⟩
  · have l := power w (fun j => u j t) pw bal
    simp only [d,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    exact sub_le_self _ l
  intro i _
  by_cases z : c i = 0
  · have b : d i = 0 := (flow i).unique (by simp [z]; exact hasDerivAt_const _ _)
    simp only [z,b,zero_mul,mul_zero,zero_div]
    exact hasDerivAt_const _ _
  have a : HasDerivAt (u i) (d i/c i) t := by
    convert (flow i).div_const (c i) using 1
    funext s
    field_simp
  convert ((a.pow 2).const_mul (c i)).div_const 2 using 1
  field_simp
  ring

#print axioms quadratic_network
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

import NetSlowCoreAbundantFiniteReadings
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

theorem capacity_network (η : ℝ) (w : ι → ι → ℝ) (c : ι → ℝ) (o : ι)
    (u r : ι → ℝ → ℝ) (d : ℝ → ℝ)
    (pw : ∀ i j, 0 ≤ w i j) (pu : ∀ i, 0 < u i t)
    (bal : ∀ i, ∑ j, w i j = ∑ j, w j i)
    (du : ∀ i, HasDerivAt (u i) (r i t) t) (dd : HasDerivAt d G t)
    (flow : ∀ s i, outgoing w (fun j => u j s) i =
      (if i = o then d s else 0) - c i*r i s) :
    ∃ z ≤ supply η (u o t) (r o t) (d t) G,
      HasDerivAt (fun s => ∑ i, c i*cost η (u i s) (r i s)) z t := by
  let R := fun i s => if c i = 0 then r i t else r i s
  have eq (i) : R i t = r i t := by simp [R]
  have a (i) : HasDerivAt (fun s => c i*R i s)
      ((if i = o then G else 0) - outgoing w (fun j => r j t) i) t := by
    have h : HasDerivAt (fun s => if i = o then d s else 0) (if i = o then G else 0) t := by
      split_ifs
      · exact dd
      exact hasDerivAt_const _ _
    have b : HasDerivAt (fun s => outgoing w (fun j => u j s) i)
        (outgoing w (fun j => r j t) i) t :=
      HasDerivAt.fun_sum fun j _ => ((du i).sub (du j)).const_mul (w i j)
    convert h.sub b using 1
    funext s
    simp only [Pi.sub_apply,flow,sub_sub_cancel]
    unfold R
    split
    · rename_i z; rw [z,zero_mul,zero_mul]
    rfl
  have h (i) : DifferentiableAt ℝ (R i) t := by
    by_cases z : c i = 0
    · simp [R,z,differentiableAt_const]
    convert ((a i).div_const (c i)).differentiableAt using 1
    funext s
    field_simp
  have acc (i) : outgoing w (fun j => R j t) i =
      (if i = o then G else 0) - c i*deriv (R i) t := by
    have e := (a i).unique ((h i).hasDerivAt.const_mul (c i))
    simp only [eq]
    linarith only [e]
  have z := network η w c o u R (fun i => deriv (R i) t) pw pu bal
    (fun i => by rw [eq]; exact du i) (fun i => (h i).hasDerivAt)
    (fun i => by simp only [eq]; exact flow t i) acc
  have same (s i) : c i*cost η (u i s) (R i s) = c i*cost η (u i s) (r i s) := by
    by_cases e : c i = 0 <;> simp [R,e]
  simpa only [same,eq] using z

#print axioms capacity_network
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

import NetSlowCoreAbundantFiniteQuadratic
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

theorem quadratic_pair (η : ℝ) (w : ι → ι → ℝ) (c : ι → ℝ) (o : ι)
    (u r : ι → ℝ → ℝ) (d : ℝ → ℝ)
    (pw : ∀ i j, 0 ≤ w i j)
    (bal : ∀ i, ∑ j, w i j = ∑ j, w j i)
    (du : ∀ i, HasDerivAt (u i) (r i t) t) (dd : HasDerivAt d G t)
    (flow : ∀ s i, outgoing w (fun j => u j s) i =
      (if i = o then d s else 0) - c i*r i s) :
    ∃ z ≤ u o t*d t+η^2*(r o t*G),
      HasDerivAt (fun s => (∑ i, c i*(u i s)^2/2)+η^2*(∑ i, c i*(r i s)^2/2)) z t := by
  have a (i) : HasDerivAt (fun s => c i*r i s)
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
  obtain ⟨z,b,dz⟩ := quadratic_network w c o r pw bal a
  have f (i) : HasDerivAt (fun s => c i*u i s)
      ((if i = o then d t else 0) - outgoing w (fun j => u j t) i) t := by
    rw [flow,sub_sub_cancel]
    exact (du i).const_mul _
  obtain ⟨y,l,dy⟩ := quadratic_network w c o u pw bal f
  exact ⟨_,add_le_add l (mul_le_mul_of_nonneg_left b (sq_nonneg η)),dy.add (dz.const_mul _)⟩

#print axioms quadratic_pair
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

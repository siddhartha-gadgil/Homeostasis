import NetSlowCoreAbundantFiniteLinear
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

def linearPotential (v : Fin 11 → ℝ) (η : ℝ) (z : Species) :=
  (linearStorage v η (z 0) (speed q v U V z 0) (reaction q v z)-quadratic g v η z)/(η*v 0)

theorem linear_cont (v : Fin 11 → ℝ) (η : ℝ) : Continuous (linearPotential g v η) := by
  obtain ⟨c,e⟩ := signal_cont g v 0 1
  have d := (reading_cont q v U V).2
  unfold linearPotential linearStorage reaction quadratic
  fun_prop

theorem linear_inequality (h : System P L q v x) (w : Times q U V) (pw : 1 ≤ P)
    (zero : v 10 = 0) (t : ℝ) :
    let η := timeScale q v
    ∃ p ≥ (x t 0+η*deriv (fun s => x s 0) t)*deriv (fun s => x s 6) t,
      HasDerivAt (fun s => linearPotential g v η (x s)) p t := by
  intro η
  obtain ⟨_,_,_,_,_,po⟩ := box_positive pw h.rates
  let k := v 9+q 10+q 9
  have pk : 0 < k := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (h.nonneg 9) po)
    (h.rates.1 9).1
  have pe : 0 < η := inv_pos.mpr pk
  let Y₁ := deriv (fun s => x s 6) t
  let r := fun s => speed q v U V (x s) 0
  let b := fun s => reaction q v (x s)
  let d := fun s => input q (x s)
  have da : HasDerivAt (fun s => x s 0) (r t) t := (read_deriv h w t).2 0
  have dy : HasDerivAt (fun s => x s 6) Y₁ t := (smooth h w t).2.hasDerivAt
  have db : HasDerivAt b (v 6*r t+v 0*Y₁-k*b t) t := by
    have f := ((da.const_mul (v 6)).add (dy.const_mul (v 0))).sub ((h.binding t).const_mul k)
    convert f using 1
    funext s
    simp [b,reaction,zero,k]
  have dd : DifferentiableAt ℝ d t := by
    have dz : DifferentiableAt ℝ (fun s => x s 1) t := ((read_deriv h w t).2 1).differentiableAt
    have dh := (h.binding t).differentiableAt
    simp only [d,input,poolDrive,Matrix.cons_val_zero]
    exact (((dz.const_mul _).sub (da.differentiableAt.const_mul _)).sub
      ((da.differentiableAt.add dh).const_mul _)).neg
  have dr : HasDerivAt r (-deriv d t-(v 6*r t+v 0*Y₁-k*b t)) t := dd.hasDerivAt.neg.sub db
  have a := linear_deriv (D := d t) (show η*k = 1 from inv_mul_cancel₀ pk.ne') da db dr rfl
  obtain ⟨z,hz,dz⟩ := quadratic_bound g h w η t dd.hasDerivAt
  refine ⟨_,?_,(a.sub dz).div_const (η*v 0)⟩
  rw [da.deriv]
  apply (le_div_iff₀ (mul_pos pe h.adp)).mpr
  change z ≤ x t 0*d t+η^2*(r t*deriv d t) at hz
  change (x t 0+η*r t)*Y₁*(η*v 0) ≤ _
  linarith only [hz,mul_nonneg (mul_nonneg (sq_nonneg η) (h.nonneg 6)) (sq_nonneg (r t))]

end Circuit
#print axioms Circuit.linear_inequality
#print axioms Circuit.linear_cont
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

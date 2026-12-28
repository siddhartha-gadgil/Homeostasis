import NetSlowCoreAbundantFiniteSupply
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

def timeScale (q v : Fin 11 → ℝ) := (v 9+q 10+q 9)⁻¹

def phase (v : Fin 11 → ℝ) (η : ℝ) (z : Species) :=
  let a := amount v z 0
  let h := amount v z 7
  let y := η*amount v z 6
  let r := slope η a h y (input q (amount v z))
  storage η a h y r - netCost g v η z

theorem phase_deriv (h : System P L q v x) (w : Times q U V) (pw : 1 ≤ P)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0) (t : ℝ) :
    let η := timeScale q v
    let a := fun s => amount v (x s) 0
    let y := fun s => η*amount v (x s) 6
    ∃ p ≥ (a t+η*deriv a t)*deriv y t,
      HasDerivAt (fun s => phase g v η (x s)) p t := by
  intro η a y
  obtain ⟨_,dd,da,loss₀,dS⟩ := (h.absolute st).entropy pw t
  obtain ⟨z,hz,dz⟩ := expense g h w pw st η t da dd
  refine ⟨_,?_,dS.sub dz⟩
  rw [da.deriv]
  exact le_sub_iff_add_le.mpr (add_le_add (le_add_of_nonneg_right loss₀) hz)

theorem smooth (h : System P L q v x) (w : Times q U V) (t : ℝ) :
    DifferentiableAt ℝ (fun s => x s 0) t ∧ DifferentiableAt ℝ (fun s => x s 6) t := by
  have a : HasDerivAt (fun s => x s 0) (speed q v U V (x t) 0) t := (read_deriv h w t).2 0
  obtain ⟨_,_,d,_⟩ := stages h w.hv w.ord w.add w.mul t
  refine ⟨a.differentiableAt,?_⟩
  convert (((h.rows t 2).sub d).sub (h.binding t)).differentiableAt using 1
  funext s
  simp [poolRead,Cut.total]

def potential (v : Fin 11 → ℝ) (η : ℝ) (z : Species) :=
  (phase g v η z-η*v 0*v 10*z 6)/(η*(v 10)^2)

theorem inequality (h : System P L q v x) (w : Times q U V) (pw : 1 ≤ P)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0) (pr : 0 < v 10) (t : ℝ) :
    let η := timeScale q v
    ∃ p ≥ (x t 0+η*deriv (fun s => x s 0) t)*deriv (fun s => x s 6) t,
      HasDerivAt (fun s => potential g v η (x s)) p t := by
  intro η
  obtain ⟨_,_,_,_,_,po⟩ := box_positive pw h.rates
  have pe : 0 < η := inv_pos.mpr
    (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (h.nonneg 9) po) (h.rates.1 9).1)
  obtain ⟨a,y⟩ := smooth h w t
  obtain ⟨p,b,d⟩ := phase_deriv g h w pw st t
  refine ⟨_,?_,(d.sub (y.hasDerivAt.const_mul (η*v 0*v 10))).div_const (η*(v 10)^2)⟩
  have da := ((a.hasDerivAt.const_mul (v 10)).const_add (v 0)).deriv
  have dy := (((y.hasDerivAt.const_mul (v 10)).const_add (v 6)).const_mul η).deriv
  simp only [amount,reference,Matrix.cons_val_zero] at b
  change (v 0+v 10*x t 0+η*deriv (fun s => v 0+v 10*x s 0) t)*
    deriv (fun s => η*(v 6+v 10*x s 6)) t ≤ p at b
  rw [da,dy] at b
  apply (le_div_iff₀ (by positivity : 0 < η*(v 10)^2)).mpr
  linarith only [b]

end Circuit
#print axioms Circuit.inequality
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

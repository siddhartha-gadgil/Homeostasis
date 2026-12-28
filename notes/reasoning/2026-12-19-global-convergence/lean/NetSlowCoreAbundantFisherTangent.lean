import NetSlowCoreAbundantFisherInput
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

namespace Fisher
open Circuit
variable {U V : ℝ} (g : Circuit.Gains q U V)

open PhaseJet.GrowthTest
set_option maxHeartbeats 2000000
def linPotential (v : Fin 11 → ℝ) (η σ : ℝ) (z : Species) :=
  (linStore v η σ (z 0) (Circuit.speed q v U V z 0) (FiniteBinding.reaction q v z)-linearCharge g η σ (Circuit.signal g 0 1 z) (Circuit.rate g v 1 z))/(η*v 0)

theorem lin_cont (v : Fin 11 → ℝ) (η σ : ℝ) : Continuous (linPotential g v η σ) := by
  obtain ⟨c,e⟩ := signal_cont g v 0 1
  have d := (reading_cont q v U V).2
  unfold linPotential linStore reaction linearCharge quadStore reserve drain mean
  fun_prop

theorem lin_inequality (h : System P L q v x) (w : Times q U V) (pw : 1 ≤ P)
    (cmp : q 1+q 2 ≤ v 9+q 10) (zero : v 10 = 0) (t : ℝ) :
    let η := timeScale q v
    let σ := shorter q v
    ∃ p ≥ (x t 0+σ*deriv (fun s => x s 0) t)*deriv (fun s => x s 6) t,
      HasDerivAt (fun s => linPotential g v η σ (x s)) p t := by
  intro η σ
  have ps : 0 < σ := (timescale pw h cmp).2.2.2
  obtain ⟨_,_,_,_,_,po⟩ := box_positive pw h.rates
  let k := v 9+q 10+q 9
  have pk : 0 < k := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (h.nonneg 9) po)
    (h.rates.1 9).1
  have pe : 0 < η := inv_pos.mpr pk
  let Y₁ := deriv (fun s => x s 6) t
  let r := fun s => Circuit.speed q v U V (x s) 0
  let b := fun s => FiniteBinding.reaction q v (x s)
  let d := fun s => input q (x s)
  have da : HasDerivAt (fun s => x s 0) (r t) t := (Circuit.read_deriv h w t).2 0
  have dy : HasDerivAt (fun s => x s 6) Y₁ t := (smooth h w t).2.hasDerivAt
  have db : HasDerivAt b (v 6*r t+v 0*Y₁-k*b t) t := by
    have f := ((da.const_mul (v 6)).add (dy.const_mul (v 0))).sub ((h.binding t).const_mul k)
    convert f using 1
    funext s
    simp [b,reaction,zero,k]
  have dd : DifferentiableAt ℝ d t := by
    have dz : DifferentiableAt ℝ (fun s => x s 1) t := ((Circuit.read_deriv h w t).2 1).differentiableAt
    have dh := (h.binding t).differentiableAt
    simp only [d,input,poolDrive,Matrix.cons_val_zero]
    exact (((dz.const_mul _).sub (da.differentiableAt.const_mul _)).sub
      ((da.differentiableAt.add dh).const_mul _)).neg
  have dr : HasDerivAt r (-deriv d t-(v 6*r t+v 0*Y₁-k*b t)) t := dd.hasDerivAt.neg.sub db
  have a := lin_deriv (σ := σ) (D := d t) (show η*k = 1 from inv_mul_cancel₀ pk.ne') da db dr rfl
  obtain ⟨z,hz,dz⟩ := linear_input g h w pw cmp dd.hasDerivAt
  refine ⟨_,?_,(a.sub dz).div_const (η*v 0)⟩
  rw [da.deriv]
  apply (le_div_iff₀ (mul_pos pe h.adp)).mpr
  change z ≤ x t 0*d t+η*σ*(r t*deriv d t)-(η-σ)*((r t)^2+d t*r t) at hz
  change (x t 0+σ*r t)*Y₁*(η*v 0) ≤ _
  linarith only [hz,mul_nonneg (mul_nonneg (mul_nonneg pe.le ps.le) (h.nonneg 6)) (sq_nonneg (r t))]


end Fisher
#print axioms Fisher.lin_cont
#print axioms Fisher.lin_inequality
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

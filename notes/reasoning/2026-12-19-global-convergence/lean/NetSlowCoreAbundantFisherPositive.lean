import NetSlowCoreAbundantFisherTangent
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
def shiftPhase (v : Fin 11 → ℝ) (η σ : ℝ) (z : Species) :=
  let a := amount v z 0
  let h := amount v z 7
  let y := η*amount v z 6
  let r := FiniteBinding.slope η a h y (input q (amount v z))
  shiftStore η σ a h y r - charge g η σ (Circuit.signal g (v 0) (v 10) z) (Circuit.rate g v (v 10) z)

theorem shiftPhase_deriv (h : System P L q v x) (w : Times q U V) (pw : 1 ≤ P)
    (cmp : q 1+q 2 ≤ v 9+q 10) (st : ∀ i, poolDrive q (reference v) 0 i = 0) (t : ℝ) :
    let η := timeScale q v
    let σ := shorter q v
    let a := fun s => amount v (x s) 0
    let y := fun s => η*amount v (x s) 6
    ∃ p ≥ (a t+σ*deriv a t)*deriv y t,
      HasDerivAt (fun s => shiftPhase g v η σ (x s)) p t := by
  intro η σ a y
  let H := fun s => amount v (x s) 7
  let D := fun s => input q (amount v (x s))
  let r := fun s => FiniteBinding.slope η (a s) (H s) (y s) (D s)
  have ha := h.absolute st
  obtain ⟨_,_,pe,ps⟩ := timescale pw h cmp
  have pa : 0 < a t := ha.adp_positive pw t
  have dh : HasDerivAt H ((a t*y t-H t)/η) t := by
    convert ha.binding t using 1
    have pk : 0 < v 9+q 10+q 9 := inv_pos.mp pe
    unfold a y H η timeScale
    field_simp
  obtain ⟨dy,dd,da,_,_⟩ := ha.entropy pw t
  have dr : HasDerivAt r (-deriv D t-(r t*y t+a t*deriv y t-(a t*y t-H t)/η)/η) t :=
    dd.neg.sub (((da.mul dy).sub dh).div_const η)
  have bind : a t*y t = H t+η*((a t*y t-H t)/η) := by
    rw [mul_div_cancel₀ _ pe.ne']; ring
  have bal : r t+(a t*y t-H t)/η = -D t := by unfold r FiniteBinding.slope; ring
  have dS := shift_derivative (σ := σ) pa da dh dy dr bind bal pe
  have loss₀ := loss_nonneg (r := r t) ps.le pa.le (ha.nonneg t 7 (by decide))
    (mul_nonneg pe.le (ha.nonneg t 6 (by decide)))
  obtain ⟨z,hz,dz⟩ := positive_input g h w pw cmp st da dd
  refine ⟨_,?_,dS.sub dz⟩
  rw [show deriv a t = r t from da.deriv]
  exact le_sub_iff_add_le.mpr (add_le_add (le_add_of_nonneg_right loss₀) hz)

def posPotential (v : Fin 11 → ℝ) (η σ : ℝ) (z : Species) :=
  (shiftPhase g v η σ z-η*v 0*v 10*z 6)/(η*(v 10)^2)

theorem pos_inequality (h : System P L q v x) (w : Times q U V) (pw : 1 ≤ P)
    (cmp : q 1+q 2 ≤ v 9+q 10) (st : ∀ i, poolDrive q (reference v) 0 i = 0) (pr : 0 < v 10) (t : ℝ) :
    let η := timeScale q v
    let σ := shorter q v
    ∃ p ≥ (x t 0+σ*deriv (fun s => x s 0) t)*deriv (fun s => x s 6) t,
      HasDerivAt (fun s => posPotential g v η σ (x s)) p t := by
  intro η σ
  obtain ⟨_,_,_,_,_,po⟩ := box_positive pw h.rates
  have pe : 0 < η := inv_pos.mpr
    (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (h.nonneg 9) po) (h.rates.1 9).1)
  obtain ⟨a,y⟩ := smooth h w t
  obtain ⟨p,b,d⟩ := shiftPhase_deriv g h w pw cmp st t
  refine ⟨_,?_,(d.sub (y.hasDerivAt.const_mul (η*v 0*v 10))).div_const (η*(v 10)^2)⟩
  have da := ((a.hasDerivAt.const_mul (v 10)).const_add (v 0)).deriv
  have dy := (((y.hasDerivAt.const_mul (v 10)).const_add (v 6)).const_mul η).deriv
  simp only [amount,reference,Matrix.cons_val_zero] at b
  change (v 0+v 10*x t 0+σ*deriv (fun s => v 0+v 10*x s 0) t)*
    deriv (fun s => η*(v 6+v 10*x s 6)) t ≤ p at b
  rw [da,dy] at b
  apply (le_div_iff₀ (by positivity : 0 < η*(v 10)^2)).mpr
  linarith only [b]


end Fisher
#print axioms Fisher.shiftPhase_deriv
#print axioms Fisher.pos_inequality
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

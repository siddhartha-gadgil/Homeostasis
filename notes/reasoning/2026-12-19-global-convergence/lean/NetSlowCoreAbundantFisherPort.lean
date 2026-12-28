import NetSlowCoreAbundantFisherBinding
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

def linStore (v : Fin 11 → ℝ) (η σ : ℝ) (a r b : ℝ) :=
  η*(a*b)-(1+η*v 6)*a^2/2-η*σ*r^2/2

set_option maxHeartbeats 1000000 in
theorem lin_deriv {a r b : ℝ → ℝ} {η σ k Y₁ : ℝ}
    (ek : η*k = 1) (da : HasDerivAt a (r t) t)
    (db : HasDerivAt b (v 6*r t+v 0*Y₁-k*b t) t)
    (dr : HasDerivAt r (-G-(v 6*r t+v 0*Y₁-k*b t)) t)
    (bal : r t = -D-b t) :
    HasDerivAt (fun s => linStore v η σ (a s) (r s) (b s))
      (η*v 0*((a t+σ*r t)*Y₁)+η*σ*v 6*(r t)^2+
        (a t*D+η*σ*(r t*G)-(η-σ)*((r t)^2+D*r t))) t := by
  have y := (((da.mul db).const_mul η).sub
    (((da.pow 2).const_mul (1+η*v 6)).div_const 2)).sub
    (((dr.pow 2).const_mul (η*σ)).div_const 2)
  convert y using 1
  all_goals try rfl
  rw [show D = -r t-b t by linarith only [bal] ]
  norm_num
  linarith only [congrArg (fun z => z*a t*b t) ek,congrArg (fun z => z*σ*r t*b t) ek]

open PhaseJet.GrowthTest

theorem timescale (pw : 1 ≤ P) (h : System P L q v x)
    (cmp : q 1+q 2 ≤ v 9+q 10) :
    speedOf q ≤ v 9+q 10+q 9 ∧ shorter q v = (v 9+q 10+q 9+q 0/3)⁻¹ ∧
    0 < timeScale q v ∧ 0 < shorter q v := by
  have le : speedOf q ≤ v 9+q 10+q 9 := by unfold speedOf; linarith only [cmp]
  have eq : shorter q v = (v 9+q 10+q 9+q 0/3)⁻¹ := by unfold shorter; ring
  have p := (speed_pos pw h.rates).trans_le le
  have a := (box_positive pw h.rates).1
  exact ⟨le,eq,inv_pos.mpr p,lt_of_lt_of_le (inv_pos.mpr (by positivity)) eq.ge⟩

theorem ports (h : System P L q v x) (w : Times q U V) (pw : 1 ≤ P)
    (b c : ℝ) {d : ℝ → ℝ} (e : ∀ s, d s = c*input q (x s)) (dd : HasDerivAt d G t) :
    let X := Circuit.signal g b c (x t)
    let R := Circuit.rate g v c (x t)
    d t = q 0*(X 0-drain g X) ∧ G = q 0*(R 0-drain g R) := by
  have a (s) : d s = q 0*(Circuit.signal g b c (x s) 0-drain g (Circuit.signal g b c (x s))) := by
    rw [← port_eq g (box_positive pw h.rates).1,Circuit.flow g h w]
    simp [Circuit.capacity,e]
  have dz : HasDerivAt (fun s => drain g (Circuit.signal g b c (x s)))
      (drain g (Circuit.rate g v c (x t))) t :=
    mean_deriv (signal_deriv g h w b c t) _ _
  refine ⟨a t,?_⟩
  rw [show d = _ from funext a] at dd
  exact dd.unique (((signal_deriv g h w b c t 0).sub dz).const_mul _)

end Fisher
#print axioms Fisher.lin_deriv
#print axioms Fisher.timescale
#print axioms Fisher.ports
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

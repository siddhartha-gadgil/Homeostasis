import NetSlowCoreAbundantFinitePair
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

def quadratic (v : Fin 11 → ℝ) (η : ℝ) (z : Species) :=
  (∑ i, capacity g i*(signal g 0 1 z i)^2/2)+η^2*(∑ i, capacity g i*(rate g v 1 z i)^2/2)

theorem quadratic_bound (h : System P L q v x) (w : Times q U V) (η t : ℝ)
    (dd : HasDerivAt (fun s => input q (x s)) G t) :
    ∃ z ≤ x t 0*input q (x t)+η^2*(speed q v U V (x t) 0*G),
      HasDerivAt (fun s => quadratic g v η (x s)) z t := by
  have f (s i) : outgoing (weights g) (signal g 0 1 (x s)) i =
      (if i = 0 then input q (x s) else 0) - capacity g i*rate g v 1 (x s) i := by
    simpa only [one_mul] using flow g h w 0 1 s i
  have a := quadratic_pair η (weights g) (capacity g) 0
    (fun i s => signal g 0 1 (x s) i) (fun i s => rate g v 1 (x s) i)
    (fun s => input q (x s)) (nonnegative g h.rates (w.hv.trans w.ord) w.hv)
    (balance g) (signal_deriv g h w _ _ t) dd f
  have l : signal g 0 1 (x t) 0 = x t 0 := by simp [signal,scaled,read]
  have r : rate g v 1 (x t) 0 = speed q v U V (x t) 0 := by simp [rate,scaled]
  rw [l,r] at a
  exact a

def linearStorage (v : Fin 11 → ℝ) (η : ℝ) (a r b : ℝ) :=
  η*(a*b)-(1+η*v 6)*a^2/2-η^2*r^2/2

set_option maxHeartbeats 1000000 in
theorem linear_deriv {a r b : ℝ → ℝ} {η k Y₁ : ℝ}
    (ek : η*k = 1) (da : HasDerivAt a (r t) t)
    (db : HasDerivAt b (v 6*r t+v 0*Y₁-k*b t) t)
    (dr : HasDerivAt r (-G-(v 6*r t+v 0*Y₁-k*b t)) t)
    (bal : r t = -D-b t) :
    HasDerivAt (fun s => linearStorage v η (a s) (r s) (b s))
      (η*v 0*((a t+η*r t)*Y₁)+η^2*v 6*(r t)^2+
        (a t*D+η^2*(r t*G))) t := by
  have y := (((da.mul db).const_mul η).sub
    (((da.pow 2).const_mul (1+η*v 6)).div_const 2)).sub
    (((dr.pow 2).const_mul (η^2)).div_const 2)
  convert y using 1
  all_goals try rfl
  rw [show D = -r t-b t by linarith only [bal] ]
  norm_num
  linarith only [congrArg (fun z => z*a t*b t) ek,congrArg (fun z => z*η*r t*b t) ek]

end Circuit
#print axioms Circuit.quadratic_bound
#print axioms Circuit.linear_deriv
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

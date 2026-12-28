import NetSlowCoreAbundantDelayFlux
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


namespace Delay
variable {q : Fin 11 → ℝ} {φ : ℝ → ℝ}

def states (q : Fin 11 → ℝ) (u : Species) : Fin 6 → ℝ :=
  ![flux q u,fluxRate q u,fluxAccel q u,q 4*u 2,q 4*atpRate q u,
    q 2*q 4*(u 1+u 2+donorPool u)]

def speeds (q : Fin 11 → ℝ) (u : Species) : Fin 6 → ℝ :=
  ![fluxRate q u,fluxAccel q u,fluxThird q u,q 4*atpRate q u,q 4*atpAccel q u,
    q 2*q 4*(freeRate q u+atpRate q u+donorRate q u)]

theorem read_deriv (h : LimitSystem P L q x) (pl : 0 < q 5) (s : ℝ) (i : Fin 6) :
    HasDerivAt (fun t => states q (x t) i) (speeds q (x s) i) s := by
  obtain ⟨d,j,_⟩ := filter_rows h pl s
  obtain ⟨t,z,_⟩ := linear_rows h pl s
  obtain ⟨a,b⟩ := flux_rows h pl s
  fin_cases i
  · exact j
  · exact a
  · exact b
  · exact t.const_mul _
  · exact (accel_rows h pl s).1.const_mul _
  exact ((z.add t).add d).const_mul _

set_option maxHeartbeats 2400000 in
theorem read_cont (q : Fin 11 → ℝ) : Continuous (states q) ∧ Continuous (speeds q) := by
  constructor <;> apply continuous_pi <;> intro i <;> fin_cases i <;>
    simp [states,speeds,fluxThird,fluxAccel,donorThird,atpAccel,donorAccel,fluxRate,
      donorRate,freeRate,atpRate,flux,donorPool] <;>
    first | fun_prop | (split_ifs <;> fun_prop)

def nRate (q : Fin 11 → ℝ) := 2*q 9+q 2+(q 3+q 4)
def hRate (q : Fin 11 → ℝ) := q 9*(q 9+q 2+(q 3+q 4))+q 2*q 4

theorem read_jet (h : LimitSystem P L q x) (pl : 0 < q 5) (s : ℝ) :
    Jet (q 9) (q 2*q 4) (q 1) (q 5*q 6) (lagP q) (lagH q) (lagWeight q)
      (hRate q) (nRate q) (q 9+(q 3+q 4)) (q 9+q 2+(q 3+q 4))
      (states q (x s)) (speeds q (x s)) := by
  refine ⟨rfl,rfl,flux_rel h pl s,rfl,?_,?_,?_⟩
  · have t := ((linear_rows h pl s).1.const_mul (q 4))
    have j := (filter_rows h pl s).2.1
    obtain ⟨a,b⟩ := flux_rows h pl s
    have d := ((j.const_mul (lagP q)).add (a.const_mul (lagH q))).add (b.const_mul (q 5*q 6))
    rw [show (fun r => q 4*x r 2) =
      (fun r => lagP q*flux q (x r)+lagH q*fluxRate q (x r)+q 5*q 6*fluxAccel q (x r))
      from funext (flux_rel h pl)] at t
    exact t.unique d
  · simp [states,atpRate]
    rw [(filter_rows h pl s).2.2]
    ring
  simp [states,speeds,freeRate,atpRate,atpAccel,donorRate,nRate,hRate]
  ring

#print axioms read_deriv
#print axioms read_cont
#print axioms read_jet
end Delay
end
end GlobalEnvZ.Crossing.Net.SlowCore

import NetSlowCoreAbundantDelayRead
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

def sector (q : Fin 11 → ℝ) : Prop :=
  3*(q 2*q 4) ≤ 2*(q 3+q 4)*(q 2+(q 3+q 4))

theorem read_coeff (pw : 1 ≤ P) (h : q ∈ rateBox P L) (pl : 0 < q 5) (cond : sector q) :
    Coeff (q 2*q 4) (q 9) (q 1) (q 10) (q 5*q 6) (lagP q) (lagH q) (lagWeight q)
      (hRate q) (nRate q) (q 9+(q 3+q 4)) (q 9+q 2+(q 3+q 4)) := by
  obtain ⟨_,pb,pc,pd,pf,po'⟩ := box_positive pw h
  rw [show lagH q = q 5+2*q 5*q 6*q 9 by unfold lagH; ring]
  exact coeff (add_pos pd pf) pc pf (le_add_of_nonneg_left pd.le) pb po' (h.1 9).1
    pl (h.1 6).1 h.2.2.2.2.2.2.2.1 cond

theorem input_row (q : Fin 11 → ℝ) (u : Species) :
    q 0*(q 2*q 4)*u 0 = mt (nRate q) (hRate q) (states q u) (speeds q u)-
      q 2*q 4*states q u 0+q 1*(states q u 4+(q 9+(q 3+q 4))*states q u 3) := by
  simp [mt,states,speeds,atpAccel,atpRate,freeRate,nRate,hRate]
  ring

theorem output_row (q : Fin 11 → ℝ) (bal : balanced u) :
    -(q 2*q 4)*splitRate q u = mt (nRate q) (hRate q) (states q u) (speeds q u)+
      q 10*states q u 5+q 2*q 4*(q 10*u 0+q 9*splitCoord u) := by
  simp [mt,states,speeds,atpAccel,atpRate,freeRate,nRate,hRate,splitRate,donorPool]
  linarith only [congrArg (fun z => q 2*q 4*q 10*z) bal.1]

theorem delayed_vanishing (pw : 1 ≤ P) (h : MovingLimit P L q x) (cond : sector q) (t : ℝ) :
    x t 0 = 0 ∧ states q (x t) = 0 := by
  obtain ⟨φ,hφ,eq⟩ := h.graph
  have pl := Instant.lag_positive pw h
  have g := h.toLimitSystem
  rw [eq t]
  apply collapse (read_cont q).1 (read_cont q).2 (read_coeff pw h.rates pl cond)
    (box_positive pw h.rates).1 hφ h.box (read_jet g pl) (read_deriv g pl) _ _ t
  · intro s
    rw [← eq s]
    exact input_row _ _
  intro s
  rw [← eq s]
  exact ⟨_,(linear_rows g pl s).2.2,output_row q (h.totals s)⟩

#print axioms read_coeff
#print axioms input_row
#print axioms output_row
#print axioms delayed_vanishing
end Delay
end
end GlobalEnvZ.Crossing.Net.SlowCore

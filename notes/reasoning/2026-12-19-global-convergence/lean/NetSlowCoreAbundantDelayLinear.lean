import NetSlowCoreAbundantDelayFilter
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

def atpRate (q : Fin 11 → ℝ) (z : Species) :=
  q 2*z 1-(q 3+q 4+q 9)*z 2
def freeRate (q : Fin 11 → ℝ) (z : Species) :=
  q 0*z 0-(q 1+q 2+q 9)*z 1+q 3*z 2+flux q z
def splitRate (q : Fin 11 → ℝ) (z : Species) :=
  q 1*z 1-q 0*z 0-flux q z+q 10*z 7-q 9*splitCoord z

theorem linear_rows (h : LimitSystem P L q x) (pl : 0 < q 5) (s : ℝ) :
    HasDerivAt (fun t => x t 2) (atpRate q (x s)) s ∧
    HasDerivAt (fun t => x t 1) (freeRate q (x s)) s ∧
    HasDerivAt (fun t => splitCoord (x t)) (splitRate q (x s)) s := by
  have a := h.rows s 0
  have y := h.rows s 2
  have t := h.rows s 1
  have d := (filter_rows h pl s).1
  have tot (s) : x s 0+x s 1+x s 2+donorPool (x s)+x s 7 = 0 := by
    unfold donorPool
    linarith only [(h.totals s).1]
  refine ⟨t,?_,?_⟩
  · convert ((a.add t).add d).neg using 1
    · funext r
      simp [poolRead]
      linarith only [tot r]
    simp [poolDrive,donorRate,freeRate]
    linarith only [congrArg (fun i => q 9*i) (tot s)]
  convert (a.sub y).add d using 1
  · funext r
    simp [poolRead,Cut.total,splitCoord]
    ring
  simp [poolDrive,Cut.total,donorRate,splitRate,splitCoord]
  ring

def atpAccel (q : Fin 11 → ℝ) (z : Species) :=
  q 2*freeRate q z-(q 3+q 4+q 9)*atpRate q z
def donorAccel (q : Fin 11 → ℝ) (z : Species) :=
  q 4*atpRate q z-q 9*donorRate q z-fluxRate q z
def donorThird (q : Fin 11 → ℝ) (z : Species) (j₂ : ℝ) :=
  q 4*atpAccel q z-q 9*donorAccel q z-j₂

theorem accel_rows (h : LimitSystem P L q x) (pl : 0 < q 5) (s : ℝ) :
    HasDerivAt (fun t => atpRate q (x t)) (atpAccel q (x s)) s ∧
    HasDerivAt (fun t => donorRate q (x t)) (donorAccel q (x s)) s := by
  obtain ⟨t,z,_⟩ := linear_rows h pl s
  obtain ⟨d,j,_⟩ := filter_rows h pl s
  exact ⟨(z.const_mul _).sub (t.const_mul _),
    ((t.const_mul _).sub (d.const_mul _)).sub j⟩

#print axioms linear_rows
#print axioms accel_rows
end Delay
end
end GlobalEnvZ.Crossing.Net.SlowCore

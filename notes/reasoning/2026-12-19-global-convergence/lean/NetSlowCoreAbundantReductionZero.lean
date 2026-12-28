import NetSlowCoreAbundantCollapse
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


namespace Instant
variable {q : Fin 11 → ℝ} {φ : ℝ → ℝ}

theorem no_donor (h : LimitSystem P L q x) (e : q 5 = 0) (t : ℝ) :
    donorPool (x t) = 0 ∧ x t 5 = 0 := by
  have b := (h.rates.1 6).1
  have a : 4*q 6 ≤ q 5 := h.rates.2.2.2.2.2.2.2.1
  have l : q 6 = 0 := by linarith only [a,b,e]
  have r := h.rows t 3
  have s := h.rows t 4
  simp [poolRead,poolDrive,e,l] at r s
  have z := r.unique (hasDerivAt_const _ _)
  have g := s.unique (hasDerivAt_const _ _)
  simp at z
  simp [z] at g
  exact ⟨z,g⟩

theorem reduced (h : LimitSystem P L q x) (e : q 5 = 0) (s : ℝ) :
    let u := x s
    HasDerivAt (fun t => x t 1)
      (q 0*u 0-q 1*u 1-q 2*u 1+(q 3+q 4)*u 2-q 9*u 1) s ∧
    HasDerivAt (fun t => x t 2) (q 2*u 1-(q 3+q 4+q 9)*u 2) s ∧
    HasDerivAt (fun t => splitCoord (x t))
      (q 1*u 1-q 0*u 0-q 4*u 2-q 10*(u 0+u 1+u 2)-q 9*splitCoord u) s := by
  have a := h.rows s 0
  have t := h.rows s 1
  have y := h.rows s 2
  have d (r) : donorPool (x r) = 0 := (no_donor h e r).1
  have total (r) : x r 0+x r 1+x r 2+x r 7 = 0 := by
    have z := d r
    unfold donorPool at z
    linarith only [(h.totals r).1,z]
  refine ⟨?_,t,?_⟩
  · convert (a.add t).neg using 1
    · funext r
      simp [poolRead]
      linarith only [total r]
    simp [poolDrive]
    linarith only [congrArg (fun i => q 9*i) (total s)]
  convert a.sub y using 1
  · funext r
    simp [poolRead,Cut.total,d,splitCoord]
  simp [poolDrive,Cut.total,d,splitCoord]
  linarith only [congrArg (fun i => q 10*i) (total s)]

#print axioms no_donor
#print axioms reduced
end Instant
end
end GlobalEnvZ.Crossing.Net.SlowCore

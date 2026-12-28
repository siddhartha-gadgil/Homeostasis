import NetSlowCoreAbundantJetGraphLift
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

namespace PhaseJet
variable {X : Species → Vector}

open Circuit
variable {U V : ℝ}


open Delay

def fourth (q : Fin 11 → ℝ) (z : Species) :=
  (donorThird q z (fluxAccel q z)-lagWeight q*fluxThird q z)/(q 5*q 6)

theorem fourth_deriv (h : LimitSystem P L q x) (pl : 0 < q 5) (n : q 6 ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => fluxThird q (x s)) (fourth q (x t)) t := by
  obtain ⟨a,b⟩ := accel_rows h pl t
  obtain ⟨c,d⟩ := flux_rows h pl t
  have e : HasDerivAt (fun s => donorAccel q (x s))
      (donorThird q (x t) (fluxAccel q (x t))) t :=
    ((a.const_mul _).sub (b.const_mul _)).sub c
  unfold fourth
  simpa only [fluxThird,ite_eq_right n,Pi.sub_apply] using
    (e.sub (d.const_mul (lagWeight q))).div_const (q 5*q 6)

theorem fourth_cont (q : Fin 11 → ℝ) : Continuous (fourth q) := by
  have a : Continuous (fluxAccel q) := (continuous_apply 2).comp (read_cont q).1
  have b : Continuous (fluxThird q) := (continuous_apply 2).comp (read_cont q).2
  have c : Continuous (fluxRate q) := (continuous_apply 1).comp (read_cont q).1
  have j : Continuous (Delay.flux q) := (continuous_apply 0).comp (read_cont q).1
  unfold fourth donorThird atpAccel donorAccel freeRate atpRate donorRate donorPool
  fun_prop

set_option maxHeartbeats 2200000 in
theorem graph_chain (h : LimitSystem P L q x) (pw : 1 ≤ P) (pl : 0 < q 5) (w : Times q U V) :
    ∃ X, Continuous X ∧ PartialChain q x X ∧ (∀ z, X z 0 = lift q U V z) ∧
      (∀ z, X z 6 = 0) ∧ (q 6 = 0 → ∀ z, X z 5 = 0) ∧
      ∀ t, exitFlux q (x t) = q 9*X (x t) 0+X (x t) 1 := by
  let g := lift q U V
  let a := fun z => Delay.flux q z-q 9*g z
  let b := fun z => fluxRate q z-q 9*a z
  let c := fun z => fluxAccel q z-q 9*b z
  let d := fun z => fluxThird q z-q 9*c z
  let e := fun z => if q 6 = 0 then (0:ℝ) else fourth q z-q 9*d z
  refine ⟨fun z => ![g z,a z,b z,c z,d z,e z,0],?_,?_,fun _ => rfl,fun _ => rfl,fun z _ => ite_eq_left z,?_⟩
  · have cg : Continuous g := (lift_reading q U V).cont
    have cj : Continuous (Delay.flux q) := (continuous_apply 0).comp (read_cont q).1
    have ca : Continuous a := cj.sub (continuous_const.mul cg)
    have cb : Continuous b := ((continuous_apply 1).comp (read_cont q).1).sub (continuous_const.mul ca)
    have cc : Continuous c := ((continuous_apply 2).comp (read_cont q).1).sub (continuous_const.mul cb)
    have cd : Continuous d := ((continuous_apply 2).comp (read_cont q).2).sub (continuous_const.mul cc)
    have ce : Continuous e := by
      unfold e; split_ifs
      · exact continuous_const
      exact (fourth_cont q).sub (continuous_const.mul cd)
    apply continuous_pi
    intro i
    fin_cases i
    exact cg
    exact ca
    exact cb
    exact cc
    exact cd
    exact ce
    exact continuous_const
  · intro t i hi
    have dg : HasDerivAt (fun s => g (x s)) (a (x t)) t := by
      simpa only [exitFlux,ite_eq_right pl.ne'] using graph_lift_deriv h pl pw w t
    have da := (Delay.filter_rows h pl t).2.1.sub (dg.const_mul (q 9))
    have db := (flux_rows h pl t).1.sub (da.const_mul (q 9))
    have dc := (flux_rows h pl t).2.sub (db.const_mul (q 9))
    fin_cases i
    · exact dg
    · exact da
    · exact db
    · exact dc
    · have n := (hi.resolve_left (by decide)).2
      change HasDerivAt (fun r => d (x r)) (e (x t)) t
      unfold e; rw [ite_eq_right n]
      exact (fourth_deriv h pl n t).sub (dc.const_mul (q 9))
    simp [usable] at hi
  intro t
  change exitFlux q (x t) = q 9*g (x t)+a (x t)
  rw [exitFlux,ite_eq_right pl.ne']
  unfold a
  ring

end PhaseJet
#print axioms PhaseJet.graph_chain
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

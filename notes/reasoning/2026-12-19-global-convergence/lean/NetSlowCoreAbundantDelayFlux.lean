import NetSlowCoreAbundantDelayLinear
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

def fluxAccel (q : Fin 11 → ℝ) (u : Species) :=
  if q 6 = 0 then donorAccel q u/q 5 else
    (donorRate q u-lagWeight q*fluxRate q u)/(q 5*q 6)
def fluxThird (q : Fin 11 → ℝ) (u : Species) :=
  if q 6 = 0 then donorThird q u (fluxAccel q u)/q 5 else
    (donorAccel q u-lagWeight q*fluxAccel q u)/(q 5*q 6)

theorem flux_rows (h : LimitSystem P L q x) (pl : 0 < q 5) (s : ℝ) :
    HasDerivAt (fun t => fluxRate q (x t)) (fluxAccel q (x s)) s ∧
    HasDerivAt (fun t => fluxAccel q (x t)) (fluxThird q (x s)) s := by
  obtain ⟨d,j,_⟩ := filter_rows h pl s
  obtain ⟨a,g⟩ := accel_rows h pl s
  have j₂ : HasDerivAt (fun t => fluxRate q (x t)) (fluxAccel q (x s)) s := by
    unfold fluxRate fluxAccel
    split_ifs
    · exact g.div_const _
    exact (d.sub (j.const_mul _)).div_const _
  refine ⟨j₂,?_⟩
  by_cases z : q 6 = 0
  · have r : HasDerivAt (fun t => donorAccel q (x t)) (donorThird q (x s) (fluxAccel q (x s))) s :=
      ((a.const_mul _).sub (g.const_mul _)).sub j₂
    simp only [fluxThird,z,ite_true]
    simpa only [fluxAccel,z,ite_true] using r.div_const (q 5)
  simp only [fluxAccel,fluxThird,z,ite_false]
  simpa only [fluxAccel,z,ite_false,Pi.sub_apply] using (g.sub (j₂.const_mul (lagWeight q))).div_const (q 5*q 6)

def lagP (q : Fin 11 → ℝ) := 1+q 5*q 9+q 5*q 6*(q 9)^2
def lagH (q : Fin 11 → ℝ) := q 5+2*(q 5*q 6)*q 9

theorem flux_rel (h : LimitSystem P L q x) (pl : 0 < q 5) (s : ℝ) :
    q 4*x s 2 = lagP q*flux q (x s)+lagH q*fluxRate q (x s)+q 5*q 6*fluxAccel q (x s) := by
  obtain ⟨d,j,r⟩ := filter_rows h pl s
  have a := (flux_rows h pl s).1
  have e := (j.const_mul (lagWeight q)).add (a.const_mul (q 5*q 6))
  have f : (fun t => donorPool (x t)) =
      (fun t => lagWeight q*flux q (x t))+(fun t => q 5*q 6*fluxRate q (x t)) :=
    funext fun t => (filter_rows h pl t).2.2
  rw [f] at d
  have eq := d.unique e
  unfold donorRate at eq
  rw [r] at eq
  unfold lagP lagH
  unfold lagWeight at eq
  linarith only [eq]

#print axioms flux_rows
#print axioms flux_rel
end Delay
end
end GlobalEnvZ.Crossing.Net.SlowCore

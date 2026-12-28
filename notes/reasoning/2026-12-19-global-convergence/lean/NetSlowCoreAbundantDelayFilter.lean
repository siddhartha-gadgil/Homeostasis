import NetSlowCoreAbundantDelayCollapse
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

def flux (q : Fin 11 → ℝ) (u : Species) :=
  if q 6 = 0 then donorPool u/q 5 else q 7*u 5/q 6
def donorRate (q : Fin 11 → ℝ) (u : Species) :=
  q 4*u 2-q 9*donorPool u-flux q u
def lagWeight (q : Fin 11 → ℝ) := q 5+q 5*q 6*q 9
def fluxRate (q : Fin 11 → ℝ) (u : Species) :=
  if q 6 = 0 then donorRate q u/q 5 else
    (donorPool u-lagWeight q*flux q u)/(q 5*q 6)

set_option maxHeartbeats 1800000 in
theorem filter_balances (rates : q ∈ rateBox P L) (rows : poolEquations q x) (pl : 0 < q 5) (s : ℝ) :
    HasDerivAt (fun t => donorPool (x t)) (donorRate q (x s)) s ∧
    HasDerivAt (fun t => flux q (x t)) (fluxRate q (x s)) s ∧
    donorPool (x s) = lagWeight q*flux q (x s)+q 5*q 6*fluxRate q (x s) := by
  have id : q 5*q 7*q 8 = q 6 := rates.2.2.2.2.2.2.2.2.2
  have a := rows s 3
  have b := rows s 4
  simp [poolRead,poolDrive] at a b
  have d : HasDerivAt (fun t => donorPool (x t)) (donorRate q (x s)) s := by
    by_cases z : q 6 = 0
    · have e (t) : q 7*x t 5 = 0 := by
        have r := rows t 4
        simp [poolRead,poolDrive,z] at r
        have g := r.unique (hasDerivAt_const _ _)
        have j := (mul_eq_zero.mp (show q 5*(q 7*q 8) = 0 by rw [← mul_assoc,id,z])).resolve_left pl.ne'
        linarith only [congrArg (fun r => q 7*r) g,congrArg (fun r => r*donorPool (x t)) j]
      simp only [e,sub_zero] at a
      convert a.div_const (q 5) using 1
      · funext t
        field_simp
      simp [donorRate,flux,z]
      field_simp
      ring
    have c := (b.div_const (q 6)).const_mul (q 7)
    convert (a.div_const (q 5)).add c using 1
    · funext t
      simp [z,pl.ne']
    simp [donorRate,flux,z]
    field_simp
    linarith only [congrArg (fun r => r*donorPool (x s)) id]
  refine ⟨d,?_,?_⟩
  · by_cases z : q 6 = 0
    · simpa [flux,fluxRate,z] using d.div_const (q 5)
    convert ((b.div_const (q 6)).const_mul (q 7)).div_const (q 6) using 1
    · funext t
      simp [flux,z]
    simp [fluxRate,flux,z,lagWeight]
    field_simp
    linarith only [congrArg (fun r => r*donorPool (x s)) id]
  by_cases z : q 6 = 0
  · simp [lagWeight,z,flux,mul_div_cancel₀ _ pl.ne']
  simp [fluxRate,z,mul_div_cancel₀ _ (mul_ne_zero pl.ne' z)]

theorem filter_rows (h : LimitSystem P L q x) (pl : 0 < q 5) (s : ℝ) :
    HasDerivAt (fun t => donorPool (x t)) (donorRate q (x s)) s ∧
    HasDerivAt (fun t => flux q (x t)) (fluxRate q (x s)) s ∧
    donorPool (x s) = lagWeight q*flux q (x s)+q 5*q 6*fluxRate q (x s) :=
  filter_balances h.rates h.rows pl s

#print axioms filter_rows
end Delay
end
end GlobalEnvZ.Crossing.Net.SlowCore

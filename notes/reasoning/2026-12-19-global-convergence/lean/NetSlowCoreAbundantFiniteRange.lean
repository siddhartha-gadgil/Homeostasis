import NetSlowCoreAbundantDelayGlobal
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

def values (u : AbundantPath P) : Fin 11 → ℝ :=
  ![u.rates 8*u.ref 0,u.rates 8*u.ref 1,u.rates 8*u.ref 2,u.rates 8*u.ref 3,
    u.rates 8*(u.regulator-u.ref 4),u.rates 8*u.ref 5,u.rates 8*u.ref 6,
    u.rates 8*u.ref 7,u.rates 8*u.sensor,u.rates 9,u.rates 8*u.scale]

set_option maxHeartbeats 1500000 in
theorem size_bound (u : AbundantPath P)
    (bound : ∀ z ∈ u.core, u.regulator-z 4 ≤ B*u.sensor)
    (z : Species) (hz : z ∈ u.core) (i : Fin 8) :
    (if i = 4 then u.regulator-z i else z i) ∈ Icc (0:ℝ) ((1+B)*u.sensor) := by
  have n := u.invariant.nonneg z hz
  have e : z 0+z 1+z 2+z 3+z 5+z 7 = u.sensor := congrFun (u.invariant.totals z hz) 0
  have r : z 4+z 5+z 6+z 7 = u.regulator := congrFun (u.invariant.totals z hz) 1
  fin_cases i <;> norm_num [mem_Icc] <;> constructor <;>
    linarith only [n 0,n 1,n 2,n 3,n 5,n 6,n 7,e,r,bound z hz,u.he]

theorem scale_bound (u : AbundantPath P)
    (bound : ∀ z ∈ u.core, u.regulator-z 4 ≤ B*u.sensor) :
    u.scale ≤ (1+B)*u.sensor := by
  obtain ⟨i,hit⟩ := u.box.1
  rw [abs_div,abs_of_pos u.pos,div_eq_iff u.pos.ne',one_mul] at hit
  have a := size_bound u bound _ (u.mem 0) i
  have b := size_bound u bound _ u.included i
  rw [← hit,abs_le]
  simp only [mem_Icc] at a b
  split_ifs at a b <;> constructor <;> linarith only [a,b]

#print axioms size_bound
#print axioms scale_bound
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

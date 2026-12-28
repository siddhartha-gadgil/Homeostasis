import NetSlowCoreAbundantFisherCombine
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

variable {ρ X z w E Q : ℝ}

theorem quad_combine (pr : 0 < ρ) (flow : a = ρ*(w-z)) (r b : ℝ)
    (en : E ≤ X^2-w^2) (inf : Q ≤ r^2-b^2) :
    Budget ρ ((X-z)*X) (r^2-a^2) (r^2) ((X-z)*r)
      (E/2+(w-z)*z) (Q+2*(b-a)*a) 0 ((X-z)*(r-a)) := by
  have l : ((X-z)^2+(w-z)^2)/2 ≤ (X-z)*X-(E/2+(w-z)*z) := by linarith only [en]
  have k : Q+2*(b-a)*a ≤ r^2-a^2 := by linarith only [inf,sq_nonneg (b-a)]
  constructor
  · linarith only [l,sq_nonneg (X-z),sq_nonneg (w-z)]
  · exact k
  · have e : a^2 = ρ^2*(w-z)^2 := by rw [flow,mul_pow]
    linarith only [e,k,mul_le_mul_of_nonneg_left l (sq_nonneg ρ),
      mul_nonneg (sq_nonneg ρ) (sq_nonneg (X-z)),sq_nonneg a]
  rw [flow]
  linarith only [mul_le_mul_of_nonneg_left l pr.le,mul_nonneg pr.le (sq_nonneg (X-w))]

theorem linear_budget (pw : 1 ≤ P) (h : q ∈ rateBox P L) (w : Times q U V)
    {X R S T : Row} (r : Routed g X R) (s : Routed g R S) (t : Routed g S T) :
    let z := drain g X
    let a := drain g R
    let y := pre g X
    let b := pre g R
    Budget (speedOf q) ((X 0-z)*X 0) ((R 0)^2-a^2) ((R 0)^2) ((X 0-z)*R 0)
      (quadRate g X R/2+(y-z)*z) (quadRate g R S+2*(b-a)*a) 0 ((X 0-z)*(R 0-a)) :=
  quad_combine (speed_pos pw h) (route_filter g pw h r) _ _
    (quad_cost g pw h w r s) (quad_cost g pw h w s t)

end Fisher
#print axioms Fisher.linear_budget
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

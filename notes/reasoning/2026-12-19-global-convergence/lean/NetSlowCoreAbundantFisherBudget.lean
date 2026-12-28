import NetSlowCoreAbundantFisherCosts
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

variable {η σ ρ I J E Q H D K R : ℝ}

structure Budget (ρ D J I K E Q H R : ℝ) : Prop where
  entropy : E ≤ D
  info : Q ≤ J
  variation : I ≤ 3*ρ^2*(D-E)+3/2*(J-Q)+Q+H
  cross : K ≤ ρ*(D-E)+R

theorem budget_sign (pa : 0 < A) (pr : 0 < ρ) (le : ρ ≤ B)
    (h : Budget ρ D J I K E Q H R)
    (e : η = B⁻¹) (s : σ = (B+A/3)⁻¹) :
    A*E+(η-σ)/2*Q-(η-σ)*(H+A*R) ≤
      A*D+A*η*σ/2*J-(η-σ)*(I+A*K) := by
  have pb := pr.trans_le le
  have a : 0 < η := e.symm ▸ inv_pos.mpr pb
  have b : 0 < σ := s.symm ▸ inv_pos.mpr (by positivity)
  have delta : η-σ = A*η*σ/3 := by rw [e,s]; field_simp; ring
  have n : 0 ≤ η-σ := by rw [delta]; positivity
  have c : 0 ≤ A-(η-σ)*(3*ρ^2+A*ρ) := by
    have l : 3*ρ^2+A*ρ ≤ 3*B^2+A*B := by gcongr
    have r : A-(η-σ)*(3*B^2+A*B) = 0 := by rw [e,s]; field_simp; ring
    linarith only [mul_le_mul_of_nonneg_left l n,r]
  have eq := congrArg (fun x => x*J) delta
  linarith only [mul_nonneg c (sub_nonneg.mpr h.entropy),eq,
    mul_le_mul_of_nonneg_left h.variation n,
    mul_le_mul_of_nonneg_left h.cross (mul_nonneg n pa.le)]

end Fisher
#print axioms Fisher.budget_sign
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

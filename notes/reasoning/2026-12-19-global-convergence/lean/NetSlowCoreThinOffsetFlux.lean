import NetSlowCoreThinOffsetBound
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


theorem offset_flux (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R v) :
    ∃ s : ℝ, (k 9+k 10+k 8*v 0)*s = k 8*v 0 ∧
      ∀ (z : Species) (L H : ℝ), k 7*|(z-v) 5| ≤ L → |(z-v) 7| ≤ H →
      |s*(k 10*(z-v) 7-k 7*(z-v) 5)| ≤ driftWeight k m v*H+L := by
  let s := k 8*v 0/(k 9+k 10+k 8*v 0)
  have p := mul_pos (hk 8) (hp.1 0)
  have b := add_pos (hk 9) (hk 10)
  have d := add_pos b p
  have ps : 0 < s := div_pos p d
  have l : s ≤ 1 := (div_le_one d).mpr (by linarith only [b])
  have eq : (k 9+k 10+k 8*v 0)*s = k 8*v 0 := mul_div_cancel₀ _ d.ne'
  have a : s*k 10 ≤ driftWeight k m v := by
    have e : Critical.β k*(k 9+k 10) = k 10 := div_mul_cancel₀ _ b.ne'
    apply le_of_mul_le_mul_right _ b
    unfold driftWeight
    linarith only [mul_nonneg hm b.le,congrArg (fun r => k 8*v 0*r) e,
      congrArg (fun r => k 10*r) eq,mul_pos (mul_pos p ps) (hk 10)]
  refine ⟨s,eq,?_⟩
  intro z L H fl hh
  rw [abs_mul,abs_of_pos ps]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) ps.le).trans
  rw [mul_add,abs_mul,abs_mul,abs_of_pos (hk 10),abs_of_pos (hk 7),← mul_assoc]
  exact add_le_add (mul_le_mul a hh (abs_nonneg _) ((mul_pos ps (hk 10)).le.trans a))
    ((mul_le_of_le_one_left (mul_nonneg (hk 7).le (abs_nonneg _)) l).trans fl)

theorem drift_ceiling (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P) (o : k 10 ≤ P) :
    k 8*Critical.β k*Growth.Y k ≤ P^5 := by
  have b := add_pos (hk 9) (hk 10)
  have e : Critical.β k*(k 9+k 10) = k 10 := div_mul_cancel₀ _ b.ne'
  linarith only [mul_le_mul_of_nonneg_left (setpoint_upper hk w) (Critical.coeff hk).2.2.1.le,
    congrArg (fun r => P^4*r) e,mul_le_mul_of_nonneg_left o (by positivity : 0 ≤ P^4)]

#print axioms offset_flux
#print axioms drift_ceiling
end
end GlobalEnvZ.Crossing.Net.SlowCore

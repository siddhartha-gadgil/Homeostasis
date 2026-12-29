import NetSlowCoreBoundaryRepairOpen
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open Envelope
open Hex
namespace OrbitMetric
namespace Repair
variable {C b K : ℝ}


/-- One perturbation tolerance works throughout the ATP interval, independently
of both bimolecular association constants, dilution and protein totals. -/
theorem open_binding :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C ∈ Icc 1 4, ∀ k : Nine.Rates, (∀ i, 0 < k i) →
      (∀ i, i ≠ 5 → i ≠ 8 → |k i - Wide.rates C 1 1 i| < δ) →
      ∀ m E R, 0 ≤ m → 0 < E → 0 < R → (m = 0 → Growth.Y k < R) →
        Cut.ClassGlobal k m E R := by
  obtain ⟨δ,p,h⟩ := thick
  refine ⟨δ,p,?_⟩
  intro C hc k hk d m E R hm he hr sup
  apply of_shadow _ hk hm he hr sup
  apply h C hc
  rw [dist_pi_lt_iff p]
  intro i
  by_cases a : i = 5
  · subst i
    simpa [shadow,base,Wide.rates] using p
  by_cases b : i = 8
  · subst i
    simpa [shadow,base,Wide.rates] using p
  have e : shadow k i = k i := by
    fin_cases i <;> first | rfl | contradiction
  rw [e,Real.dist_eq]
  exact d i a b

end Repair
end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.Repair.open_binding
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

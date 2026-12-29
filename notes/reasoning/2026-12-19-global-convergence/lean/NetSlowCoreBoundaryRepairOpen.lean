import NetSlowCoreBoundaryRepairValid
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


def region : Set Nine.Rates := {k | ∃ C ∈ Icc 1 4, ∃ P, Valid C P k}

theorem thick : ∃ δ : ℝ, 0 < δ ∧ ∀ C ∈ Icc 1 4, ∀ k, dist k (base C) < δ → k ∈ region := by
  have cont : Continuous base := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [base,Wide.rates] <;> fun_prop
  have inc : base '' Icc 1 4 ⊆ interior region := by
    rintro _ ⟨C,hc,rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [near_valid hc] with k hk
    exact ⟨C,hc,_,hk⟩
  obtain ⟨δ,p,h⟩ := (isCompact_Icc.image cont).exists_thickening_subset_open isOpen_interior inc
  exact ⟨δ,p,fun C hc k d => interior_subset (h (Metric.mem_thickening_iff.mpr
    ⟨base C,⟨C,hc,rfl⟩,d⟩))⟩

def shadow (k : Nine.Rates) : Nine.Rates :=
  ![k 0,k 1,k 2,k 3,k 4,1,k 6,k 7,1,k 9,k 10]

theorem shadow_op (k : Nine.Rates) : op (shadow k) = op k := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  fin_cases i <;> rfl

theorem of_shadow (h : shadow k ∈ region) (hk : ∀ i, 0 < k i)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R) (sup : m = 0 → Growth.Y k < R) :
    Cut.ClassGlobal k m E R := by
  obtain ⟨C,hc,P,h⟩ := h
  unfold Valid slack at h
  rw [shadow_op] at h
  have par : legal (k,m,E,R) := ⟨hk,hm,he,hr⟩
  exact tie_all 1 par (good P hc) (reset_p P hc) (reset_r P hc)
    (reset_a P hc) (reset_y P hc) (test (k := k) hc h) par sup

end Repair
end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.Repair.of_shadow
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

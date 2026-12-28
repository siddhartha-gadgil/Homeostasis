import NetSlowCoreAbundantDescent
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
variable {A B O g f r o m Z T a d : ℝ}
variable {φ : ℝ → ℝ}

def primitive (φ : ℝ → ℝ) (d : ℝ) := ∫ r in (0:ℝ)..d, φ r

theorem phi_cont (h : φ ∈ splitFamily) : Continuous φ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε pe
  refine ⟨ε,pe,fun y l => ?_⟩
  rw [Real.dist_eq] at l ⊢
  exact (split_lip h y x).trans_lt l

theorem prim_diff (h : φ ∈ splitFamily) (d : ℝ) :
    HasDerivAt (primitive φ) (φ d) d :=
  intervalIntegral.integral_hasDerivAt_right ((phi_cont h).intervalIntegrable 0 d)
    ((phi_cont h).stronglyMeasurableAtFilter _ _) (phi_cont h).continuousAt

theorem prim_bounds (h : φ ∈ splitFamily) (d : ℝ) :
    0 ≤ primitive φ d ∧ primitive φ d ≤ φ d*d := by
  have mono : Monotone φ := fun _ _ l => (h.2 _ _ l).1
  have z : primitive φ 0 = 0 := by simp [primitive]
  have c : Continuous (primitive φ) :=
    continuous_iff_continuousAt.mpr fun r => (prim_diff h r).continuousAt
  rcases lt_trichotomy 0 d with p|p|p
  · obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope _ _ p c.continuousOn (fun r _ => prim_diff h r)
    have g := (eq_div_iff (sub_pos.mpr p).ne').mp e
    rw [sub_zero,z,sub_zero] at g
    rw [← g]
    exact ⟨mul_nonneg (h.1.symm.trans_le (mono hu.1.le)) p.le,mul_le_mul_of_nonneg_right (mono hu.2.le) p.le⟩
  · simp [← p,z]
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope _ _ p c.continuousOn (fun r _ => prim_diff h r)
  have g := (eq_div_iff (sub_pos.mpr p).ne').mp e
  have a : φ u ≤ 0 := (mono hu.2.le).trans_eq h.1
  rw [show primitive φ d = φ u*d by linarith only [g,z] ]
  exact ⟨mul_nonneg_of_nonpos_of_nonpos a p.le,mul_le_mul_of_nonpos_right (mono hu.1.le) p.le⟩

#print axioms phi_cont
#print axioms prim_diff
#print axioms prim_bounds
end Instant
end
end GlobalEnvZ.Crossing.Net.SlowCore

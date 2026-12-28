import NetSlowCoreSixCollapse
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


theorem six_output (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hu : u ∈ S) :
    m*(u 6+u 7) ≤ speed k E R*E := by
  obtain ⟨z,hz,mx,eq⟩ := maximum hs hu 0 0 0 1 1
  simp [loadX,read] at mx eq
  obtain ⟨w,hw,mw⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩ (continuous_apply 5).continuousOn
  obtain ⟨x,hx,mem,dx⟩ := hs.lift w hw
  have loc : IsLocalMax (fun t => x t 5) 0 :=
    Eventually.of_forall fun t => by dsimp; rw [hx]; exact mw (mem t)
  have e := loc.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dx 0) 5)
  rw [hx] at e
  have fl := flux_stationary hk hm he (show w ∈ pool E R from ⟨hs.nonneg _ hw,hs.totals _ hw⟩) e
  simp [velocity,envz_field] at eq
  linarith only [eq,fl,mul_le_mul_of_nonneg_left mx hm,
    mul_le_mul_of_nonneg_left (show z 5 ≤ w 5 from mw hz) (hk 7).le,
    mul_nonneg (hk 10).le (hs.nonneg z hz 7)]

#print axioms six_output

end
end GlobalEnvZ.Crossing.Net.SlowCore

import NetSlowCoreFlowWindow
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

def prodGap (k : Nine.Rates) (u v : Species) := k 8*(u 0*u 6-v 0*v 6)

theorem product_peak (hs : Core k m E R S) (hu : u ∈ S)
    (bound : ∀ z ∈ S, |velocity k m E R z 0+prodGap k z v| ≤ B ∧
      |velocity k m E R z 6+prodGap k z v| ≤ B) : |prodGap k u v| ≤ B := by
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun z : Species => |z 0*z 6-v 0*v 6|) by fun_prop).continuousOn
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  have a (i : Fin 8) := hasDerivAt_pi.mp (dx 0) i
  apply le_trans (b := |prodGap k z v|)
  · unfold prodGap
    rw [abs_mul,abs_mul (k 8) (z 0*z 6-v 0*v 6)]
    exact mul_le_mul_of_nonneg_left (mx hu) (abs_nonneg _)
  obtain ⟨p,q⟩ := bound z hz
  rcases (show 0 ≤ z 0 from hs.nonneg _ hz 0).eq_or_lt with e|e
  · have mn : IsLocalMin (fun t => x t 0) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hx,← e]
      exact hs.nonneg _ (mem t) 0
    have h := mn.hasDerivAt_eq_zero (a 0)
    rw [hx] at h
    simpa only [h,zero_add] using p
  let c := sg (z 0*z 6-v 0*v 6)
  have nz : c ≠ 0 := by unfold c sg; split <;> norm_num
  have loc : IsLocalMax (fun t => c*(x t 0*x t 6-v 0*v 6)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hx,show c*(z 0*z 6-v 0*v 6) = _ from AllCapture.hit _]
    exact (AllCapture.under _ _).trans (mx (mem t))
  have h := loc.hasDerivAt_eq_zero ((((a 0).mul (a 6)).sub_const (v 0*v 6)).const_mul c)
  simp only [hx] at h
  have g := (mul_eq_zero.mp h).resolve_left nz
  apply abs_le.mpr
  have n := hs.nonneg _ hz 6
  obtain ⟨l,r⟩ := abs_le.mp p
  obtain ⟨i,j⟩ := abs_le.mp q
  constructor
  · apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg e n)
    linarith only [g,mul_le_mul_of_nonneg_left i e.le,mul_le_mul_of_nonneg_left l n]
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg e n)
  linarith only [g,mul_le_mul_of_nonneg_left j e.le,mul_le_mul_of_nonneg_left r n]

#print axioms product_peak

end
end GlobalEnvZ.Crossing.Net.SlowCore

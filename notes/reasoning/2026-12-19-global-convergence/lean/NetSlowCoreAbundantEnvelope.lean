import NetSlowCoreAbundantScale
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



def ramp (z : Species) (r : ℝ) := z 0-max 0 (splitCoord z-r)

theorem ramp_slope (z : Species) (r s : ℝ) (le : r ≤ s) :
    ramp z r ≤ ramp z s ∧ ramp z s-ramp z r ≤ s-r := by
  unfold ramp
  have h : max 0 (splitCoord z-s) ≤ max 0 (splitCoord z-r) :=
    max_le_max le_rfl (sub_le_sub_left le _)
  have g : max 0 (splitCoord z-r) ≤ max 0 (splitCoord z-s)+(s-r) := by
    apply max_le
    · exact add_nonneg (le_max_left _ _) (sub_nonneg.mpr le)
    linarith only [le_max_right (0:ℝ) (splitCoord z-s)]
  constructor <;> linarith only [h,g]

theorem split_envelope (hc : IsCompact S) (hv : v ∈ S)
    (ord : ∀ u ∈ S, ∀ w ∈ S, u 0-w 0 ≤ max 0 (splitCoord u-splitCoord w)+ε*M) :
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ Monotone φ ∧
      (∀ r s, r ≤ s → φ s-φ r ≤ s-r) ∧
      ∀ u ∈ S, |u 0-v 0-φ (splitCoord u-splitCoord v)| ≤ ε*M := by
  have peak (r : ℝ) : ∃ z ∈ S, ∀ u ∈ S, ramp u r ≤ ramp z r := by
    obtain ⟨z,hz,h⟩ := hc.exists_isMaxOn ⟨v,hv⟩
      (show Continuous (fun u => ramp u r) by unfold ramp splitCoord; fun_prop).continuousOn
    exact ⟨z,hz,fun _ g => h g⟩
  choose z hz mx using peak
  let f := fun r => ramp (z r) r
  have slope (r s : ℝ) (le : r ≤ s) : f r ≤ f s ∧ f s-f r ≤ s-r := by
    unfold f
    exact ⟨(ramp_slope (z r) r s le).1.trans (mx s _ (hz r)),
      by linarith only [(ramp_slope (z s) r s le).2,mx r _ (hz s)]⟩
  have bound (u) (hu : u ∈ S) : u 0 ≤ f (splitCoord u) ∧ f (splitCoord u) ≤ u 0+ε*M := by
    unfold f
    constructor
    · simpa only [ramp,sub_self,max_self,sub_zero] using mx (splitCoord u) u hu
    unfold ramp
    linarith only [ord _ (hz (splitCoord u)) u hu]
  refine ⟨fun r => f (r+splitCoord v)-f (splitCoord v),by simp,?_,?_,?_⟩
  · intro r s le
    dsimp only
    linarith only [(slope (r+splitCoord v) (s+splitCoord v) (by linarith only [le])).1]
  · intro r s le
    dsimp only
    linarith only [(slope (r+splitCoord v) (s+splitCoord v) (by linarith only [le])).2]
  intro u hu
  dsimp only
  rw [sub_add_cancel,abs_le]
  constructor <;> linarith only [bound u hu,bound v hv]

#print axioms ramp_slope
#print axioms split_envelope
end
end GlobalEnvZ.Crossing.Net.SlowCore

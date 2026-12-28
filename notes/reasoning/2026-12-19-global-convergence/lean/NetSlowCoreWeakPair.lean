import NetSlowCoreThroughUniform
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

def weakRates (i j s : ℝ) : Nine.Rates := ![1,1,1,1,1,(i+j)/j*s^2,i,j,1,1,1]

def weakState (j s : ℝ) : Species := ![2,2,1,1/s,1/s,1/j,1,1]

theorem weak_pos {i j : ℝ} (pi : 0 < i) (pj : 0 < j) (ps : 0 < s) :
    ∀ a, 0 < weakRates i j s a := by
  intro a
  fin_cases a <;> simp [weakRates,pi,pj]
  positivity

theorem weak_pool {j : ℝ} (pj : 0 < j) (ps : 0 < s) :
    weakState j s ∈ pool (6+1/s+1/j) (2+1/s+1/j) := by
  constructor
  · intro a
    fin_cases a <;> simp [weakState] <;> positivity
  funext a
  fin_cases a
  · change (2:ℝ)+2+1+1/s+1/j+1 = 6+1/s+1/j
    ring
  change 1/s+1/j+1+1 = 2+1/s+1/j
  ring

set_option maxHeartbeats 1200000 in
theorem weak_eq {i j : ℝ} (pj : 0 < j) (ps : 0 < s) :
    velocity (weakRates i j s) 0 E R (weakState j s) = 0 := by
  funext a
  fin_cases a <;> simp [velocity,envz_field,weakState,weakRates] <;> field_simp <;> ring

theorem weak_speed {i j : ℝ} (pi : 0 < i) (pj : 0 < j) (ps : 0 < s) :
    speed (weakRates i j s) (6+1/s+1/j) (2+1/s+1/j) ≤ (8+2/j)*s^2+2*s := by
  apply le_trans (min_le_right _ _)
  simp [weakRates]
  have h := add_pos pi pj
  apply le_of_eq
  field_simp
  ring

#print axioms weak_eq
#print axioms weak_speed

set_option maxHeartbeats 1200000 in
theorem weak_global :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j s : ℝ, 0 < i → 1 ≤ j → 0 < s → s < δ →
      Cut.ClassGlobal (weakRates i j s) 0 (6+1/s+1/j) (2+1/s+1/j) := by
  obtain ⟨r,pr,run⟩ := effective_through_uniform (pair_pos zero_lt_one zero_lt_one)
    zero_lt_one zero_lt_one
  refine ⟨min 1 (r/12),by positivity,?_⟩
  intro i j s pi one ps small
  have pj := zero_lt_one.trans_le one
  have y : Growth.Y (weakRates i j s) = 1 := by norm_num [Growth.Y,envzACRValue,weakRates]
  have flux : weakRates i j s 8*(weakRates i j s 7*weakState j s 5) = 1 := by
    change 1*(j*(1/j)) = 1
    field_simp
  refine run _ (weak_pos pi pj ps) (by simp [seven,weakRates,pairRates]) _ _ _
    (by positivity) (by positivity) le_rfl (by intro; rw [y]; linarith [show 0 < 1/j by positivity,show 0 < 1/s by positivity])
    _ (weak_pool pj ps) (weak_eq pj ps) (by simp) flux.ge flux.le ?_
  apply lt_of_le_of_lt (weak_speed pi pj ps)
  obtain ⟨s1,s2⟩ := lt_min_iff.mp small
  have l : 2/j ≤ 2 := (div_le_iff₀ pj).mpr (by linarith)
  linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg s),s2,
    mul_lt_mul_of_pos_right s1 ps]

#print axioms weak_global

end
end GlobalEnvZ.Crossing.Net.SlowCore

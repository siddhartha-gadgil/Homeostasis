import NetSlowCoreThinConeWeight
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


def mobileSlope (P : ℝ) := thinPoolCost P*(1+driftCost (2*P))
def graphSlope (P : ℝ) := 4*P+mobileSlope P*P^4
def exitSlope (P : ℝ) := 16+8*graphSlope P*P*coneBase P

theorem cone_limits (pp : 1 ≤ P) :
    0 < mobileSlope P ∧ 0 < graphSlope P ∧ 0 < exitSlope P ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → η < δ →
    outputLimit P*(mobileSlope P*η) ≤ 1 ∧
    exitSlope P*η*coneTop P ≤ 1/(2*P) ∧
    graphSlope P*η*(7*coneTop P) ≤ 1 := by
  have p := zero_lt_one.trans_le pp
  have a := thinPoolCost_pos pp
  have b := driftCost_pos (show 1 ≤ 2*P by linarith)
  have c : 0 < mobileSlope P := by unfold mobileSlope; positivity
  have d : 0 < graphSlope P := by unfold graphSlope; positivity
  have e : 0 < coneBase P := by unfold coneBase; positivity
  have f : 0 < coneTop P := by unfold coneTop; positivity
  have g : 0 < exitSlope P := by unfold exitSlope; positivity
  have h : 0 < outputLimit P := by unfold outputLimit; positivity
  refine ⟨c,d,g,min (1/(outputLimit P*mobileSlope P))
    (min ((1/(2*P))/(exitSlope P*coneTop P)) (1/(graphSlope P*(7*coneTop P)))),
    by positivity,?_⟩
  intro η _ s
  obtain ⟨sa,sb⟩ := lt_min_iff.mp s
  obtain ⟨sc,sd⟩ := lt_min_iff.mp sb
  constructor
  · linarith only [(lt_div_iff₀ (mul_pos h c)).mp sa]
  constructor
  · linarith only [(lt_div_iff₀ (mul_pos g f)).mp sc]
  linarith only [(lt_div_iff₀ (show 0 < graphSlope P*(7*coneTop P) by positivity)).mp sd]

#print axioms cone_limits
end
end GlobalEnvZ.Crossing.Net.SlowCore

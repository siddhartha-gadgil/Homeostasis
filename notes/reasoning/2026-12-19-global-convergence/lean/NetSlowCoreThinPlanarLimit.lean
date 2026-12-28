import NetSlowCoreThinPlanarGraph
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


def planarScale (P : ℝ) := 8*P*localSlope P+mobileSlope P*P^4
def planarRate (P : ℝ) := 32*localSlope P+8*planarScale P*P*coneBase P
def planarSlope (P : ℝ) := 7*coneTop P*planarScale P

theorem planar_limits (pp : 1 ≤ P) :
    0 < planarScale P ∧ 0 < planarRate P ∧ 0 < planarSlope P ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → η < δ →
    planarRate P*η*coneTop P ≤ 1/(2*P) ∧
    planarScale P*η*(7*coneTop P) ≤ 1 := by
  have p := zero_lt_one.trans_le pp
  have l := (local_slope pp).1
  have m := (cone_limits pp).1
  have a : 0 < coneBase P := by unfold coneBase; positivity
  have b : 0 < coneTop P := by unfold coneTop; positivity
  have c : 0 < planarScale P := by unfold planarScale; positivity
  have d : 0 < planarRate P := by unfold planarRate; positivity
  have e : 0 < planarSlope P := by unfold planarSlope; positivity
  refine ⟨c,d,e,min ((1/(2*P))/(planarRate P*coneTop P)) (1/planarSlope P),by positivity,?_⟩
  intro η _ s
  obtain ⟨x,y⟩ := lt_min_iff.mp s
  constructor
  · linarith only [(lt_div_iff₀ (mul_pos d b)).mp x]
  have a' := (lt_div_iff₀ e).mp y
  unfold planarSlope at a'
  linarith only [a']

#print axioms planar_limits
end
end GlobalEnvZ.Crossing.Net.SlowCore

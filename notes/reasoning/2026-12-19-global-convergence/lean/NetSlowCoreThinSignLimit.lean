import NetSlowCoreThinEffectiveSigns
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


def shiftBound (P : ℝ) := planarSlope P+
  shiftCost (effectiveMass P) (3*P^5) (planarSlope P) (delayLimit P)

def errorBound (P : ℝ) := errorCost (effectiveMass P) (effectivePool P)
  (3*P^5) (planarSlope P) (delayLimit P) P

theorem sign_limits (pp : 1 ≤ P) :
    0 < shiftBound P ∧ planarSlope P ≤ shiftBound P ∧ 0 < errorBound P ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → η < δ →
      4*localSlope P*η ≤ 1 ∧ 4*localSlope P*η*shiftBound P ≤ 1/4 ∧
      4*localSlope P*η*errorBound P ≤ 1/8 := by
  have p := zero_lt_one.trans_le pp
  have l := (local_slope pp).1
  have k := (planar_limits pp).2.2.1
  have m := (cone_limits pp).1
  have dc := driftCost_pos (show 1 ≤ 2*P by linarith)
  have a : 0 < effectiveMass P := by unfold effectiveMass; positivity
  have c : 0 < effectivePool P := by unfold effectivePool; positivity
  have d : 0 < delayLimit P := by unfold delayLimit; positivity
  have b : planarSlope P ≤ shiftBound P := by
    unfold shiftBound shiftCost
    exact le_add_of_nonneg_right (by positivity)
  have ps := k.trans_le b
  have pe : 0 < errorBound P := by unfold errorBound errorCost; positivity
  refine ⟨ps,b,pe,min (1/(4*localSlope P)) (min ((1/4)/(4*localSlope P*shiftBound P))
    ((1/8)/(4*localSlope P*errorBound P))),by positivity,?_⟩
  intro η _ h
  simp only [lt_min_iff] at h
  refine ⟨?_,?_,?_⟩
  · linarith only [(lt_div_iff₀ (by positivity : 0 < 4*localSlope P)).mp h.1]
  · linarith only [(lt_div_iff₀ (by positivity : 0 < 4*localSlope P*shiftBound P)).mp h.2.1]
  linarith only [(lt_div_iff₀ (by positivity : 0 < 4*localSlope P*errorBound P)).mp h.2.2]

theorem sign_costs (pp : 1 ≤ P) (po : 0 < y) (o : y ≤ P)
    (pl : 0 < l) (dl : l ≤ delayLimit P) :
    planarSlope P+shiftCost (effectiveMass P) (3*P^5) (planarSlope P) l ≤ shiftBound P ∧
    errorCost (effectiveMass P) (effectivePool P) (3*P^5) (planarSlope P) l y ≤ errorBound P := by
  have p := zero_lt_one.trans_le pp
  have k := (planar_limits pp).2.2.1
  have m := (cone_limits pp).1
  have dc := driftCost_pos (show 1 ≤ 2*P by linarith)
  have a : 0 < effectiveMass P := by unfold effectiveMass; positivity
  have c : 0 < effectivePool P := by unfold effectivePool; positivity
  have d := pl.trans_le dl
  unfold shiftBound shiftCost errorBound errorCost
  constructor <;> gcongr

#print axioms sign_limits
#print axioms sign_costs
end
end GlobalEnvZ.Crossing.Net.SlowCore

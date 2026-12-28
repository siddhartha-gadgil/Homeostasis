import NetSlowCoreAxisTimeShift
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


open Critical.Copy Critical.Copy.Passage
variable {δ : ℝ}

theorem time_spread (pw : 0 < W) (pu : 0 < U) :
    ∃ e > 0, ∀ {k : Nine.Rates} {T p ε : ℝ} {X V : ℝ → Copy.Rows},
    (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W → 2/k 7 ≤ U →
    0 < T → 0 ≤ p → 0 < ε → p+|k 1*Sensor.ratio k*p| ≤ ε →
    4/T+ε ≤ e → 8*T*ε+2*p ≤ e →
    TimeCopy k T p X V → (∀ i j, X (-T) i-X (-T) j ≤ 1) →
    ∀ i j, X 0 i-X 0 j < 1-e := by
  obtain ⟨r,pr,small⟩ := time_small pw pu
  refine ⟨min (r/2) 1,lt_min (by positivity) zero_lt_one,?_⟩
  intro k T p ε X V hk w o j pt pp pe cost a b h diam i l
  obtain ⟨m,hm⟩ := Finite.exists_min (X (-T))
  let A := X (-T) m+1/2
  have bd (u) : |X (-T) u-A| ≤ 1/2 := by
    unfold A
    rw [abs_le]
    constructor <;> linarith only [hm u,diam u m]
  let F := fun t => timeGap T ε p A 1 (X t)
  let G := fun t => timeGap T ε p A (-1) (X t)
  have f := h.side pp (by norm_num : |(1:ℝ)|=1) bd cost
  have g := h.side pp (by norm_num : |(-1:ℝ)|=1) bd cost
  have shift (u) : timeShift p u ≤ p := by unfold timeShift; split <;> linarith
  have sum (t : ℝ) (u) : F t u+G t u ≤ 2 := by
    unfold F G timeGap
    linarith only [shift u,b.trans (min_le_right _ _)]
  have fr := f.rows g hk pe pt (fun t _ u => sum t u)
  have gr := g.rows f hk pe pt (fun t _ u => (add_comm _ _).le.trans (sum t u))
  have mem : (0:ℝ) ∈ Icc (-T) T := ⟨by linarith,pt.le⟩
  by_contra! bad
  have low : F 0 l+G 0 i ≤ r := by
    unfold F G timeGap
    linarith only [shift l,shift i,b,show min (r/2) 1 ≤ r/2 from min_le_left _ _,bad]
  have nf : 0 ≤ F 0 l := (fr.bound 0 mem l).1
  have ng : 0 ≤ G 0 i := (gr.bound 0 mem i).1
  have af : 4/T+ε ≤ r := a.trans ((min_le_left _ _).trans (by linarith))
  have y : F 0 1 < 1/4 := small hk w o j fr af l (by linarith only [low,ng])
  have z : G 0 1 < 1/4 := small hk w o j gr af i (by linarith only [low,nf])
  norm_num [F,G,timeGap,timeShift] at y z
  linarith only [y,z,mul_pos pt pe]

#print axioms time_spread
end
end GlobalEnvZ.Crossing.Net.SlowCore

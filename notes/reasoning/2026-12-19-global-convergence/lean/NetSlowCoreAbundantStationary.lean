import NetSlowCoreAbundantStaticSign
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


variable {p : ℕ → AbundantPath P} {f : Filter ℕ} {q : Fin 11 → ℝ}

theorem static_zero (pw : 1 ≤ P) (h : q ∈ rateBox P L)
    (st : ∀ i, poolDrive q u 0 i = 0) (bal : balanced u)
    (opp : u 0*u 6 ≤ 0) (link : q 9 = 0 → u 0 = 0 → u 6 = 0) : u = 0 := by
  rcases le_total 0 (u 1) with l|l
  · exact static_sign pw h st bal opp link l
  have g (i : Fin 5) : poolDrive q (-u) 0 i = -poolDrive q u 0 i := by
    fin_cases i <;> simp [poolDrive,Cut.total,donorPool] <;> ring
  have neg : balanced (-u) := by
    simp only [balanced,Pi.neg_apply]
    constructor <;> linarith only [bal.1,bal.2]
  have h' := static_sign (u := -u) pw h (fun i => by rw [g,st,neg_zero]) neg
    (by simpa using opp) (by simpa using link) (by simpa using l)
  exact neg_eq_zero.mp h'

theorem split_sign {φ : ℝ → ℝ} (h : φ ∈ splitFamily) (eq : u 0 = φ (splitCoord u)) :
    u 0*u 6 ≤ 0 := by
  rcases le_total 0 (splitCoord u) with l|l
  · obtain ⟨a,b⟩ := h.2 _ _ l
    rw [h.1,← eq] at a b
    unfold splitCoord at b
    exact mul_nonpos_of_nonneg_of_nonpos a (by linarith only [b])
  obtain ⟨a,b⟩ := h.2 _ _ l
  rw [h.1,← eq] at a b
  unfold splitCoord at b
  exact mul_nonpos_of_nonpos_of_nonneg a (by linarith only [b])

structure MovingLimit (P L : ℝ) (q : Fin 11 → ℝ) (x : ℝ → Species) : Prop
    extends LimitSystem P L q x where
  link : q 9 = 0 → ∃ D > 0, ∀ t, |x t 6| ≤ D*|x t 0|

theorem MovingLimit.stationary (h : MovingLimit P L q x) (pw : 1 ≤ P)
    (st : ∀ i, poolDrive q (x t) 0 i = 0) : x t = 0 := by
  obtain ⟨φ,hφ,eq⟩ := h.graph
  apply static_zero pw h.rates st (h.totals t) (split_sign hφ (eq t))
  intro z a
  obtain ⟨D,_,d⟩ := h.link z
  simpa [a] using d t

theorem MovingLimit.moving (h : MovingLimit P L q x) (pw : 1 ≤ P) :
    ∃ i, poolDrive q (x 0) 0 i ≠ 0 := by
  by_contra! st
  obtain ⟨i,b⟩ := h.box.1
  simp [h.stationary pw st] at b

#print axioms static_zero
#print axioms split_sign
#print axioms MovingLimit.stationary
#print axioms MovingLimit.moving
end
end GlobalEnvZ.Crossing.Net.SlowCore

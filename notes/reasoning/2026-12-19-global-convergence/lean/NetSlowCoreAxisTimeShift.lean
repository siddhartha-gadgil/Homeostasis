import NetSlowCoreAxisTimeSide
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

def timeShift (p : ℝ) (i : Copy.Row) : ℝ := if i = 0 ∨ i = 5 then p else 0

def timeGap (T ε p A s : ℝ) (X : Copy.Rows) (i : Copy.Row) :=
  1/2+4*T*ε+timeShift p i+s*(X i-A)

theorem shift_field (k : Nine.Rates) (X : Copy.Rows) (i : Copy.Row) :
    Center.field k 1 0 0 (timeGap T ε p A s X) i =
      s*Center.field k 1 0 0 X i + if i = 1 then k 1*Sensor.ratio k*p else 0 := by
  fin_cases i <;> norm_num [Center.field,timeGap,timeShift] <;> ring

structure TimeCopy (k : Nine.Rates) (T p : ℝ) (X V : ℝ → Copy.Rows) : Prop where
  cont : ∀ i, Continuous (fun t => X t i)
  deriv : ∀ t ∈ Icc (-T) T, ∀ i, HasDerivAt (fun s => X s i) (V t i) t
  approx : ∀ t ∈ Icc (-T) T, ∀ i, i ≠ 5 → |V t i-Center.field k 1 0 0 (X t) i| ≤ p
  slow : ∀ t ∈ Icc (-T) T, ∀ s : ℝ, |s| = 1 →
    s*X t 5 ≤ s*X t 0 → s*X t 5+p ≤ s*X t 3 → s*X t 5+p ≤ s*X t 4 → -p ≤ s*V t 5

variable {X V : ℝ → Copy.Rows}

theorem TimeCopy.side (h : TimeCopy k T p X V) (pp : 0 ≤ p) (hs : |s| = 1)
    (bd : ∀ i, |X (-T) i-A| ≤ 1/2) (cost : p+|k 1*Sensor.ratio k*p| ≤ ε) :
    TimeSide k T ε (fun t => timeGap T ε p A s (X t)) (fun t i => s*V t i) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    have c := h.cont i
    unfold timeGap
    fun_prop
  · intro t ht i
    exact (((h.deriv t ht i).sub_const A).const_mul s).const_add _
  · intro i
    have a : |s*(X (-T) i-A)| ≤ 1/2 := by rw [abs_mul,hs,one_mul]; exact bd i
    have b : 0 ≤ timeShift p i := by unfold timeShift; split <;> linarith
    unfold timeGap
    linarith only [(abs_le.mp a).1,b]
  · intro t ht i hi
    rw [shift_field,← sub_sub,← mul_sub]
    apply (abs_sub _ _).trans
    rw [abs_mul,hs,one_mul]
    split
    · exact (add_le_add (h.approx t ht i hi) le_rfl).trans cost
    rw [abs_zero,add_zero]
    exact (h.approx t ht i hi).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans cost)
  intro t ht a b c
  norm_num [timeGap,timeShift] at a b c
  apply le_trans _ (h.slow t ht s hs (by linarith only [a]) (by linarith only [b]) (by linarith only [c]))
  linarith only [cost,abs_nonneg (k 1*Sensor.ratio k*p)]

#print axioms shift_field
#print axioms TimeCopy.side
end
end GlobalEnvZ.Crossing.Net.SlowCore

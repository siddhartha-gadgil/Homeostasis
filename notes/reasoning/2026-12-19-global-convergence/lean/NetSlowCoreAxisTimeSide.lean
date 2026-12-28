import NetSlowCoreAxisTimeMinimum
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

structure TimeSide (k : Nine.Rates) (T ε : ℝ) (F G : ℝ → Copy.Rows) : Prop where
  cont : ∀ i, Continuous (fun t => F t i)
  deriv : ∀ t ∈ Icc (-T) T, ∀ i, HasDerivAt (fun s => F s i) (G t i) t
  init : ∀ i, 4*T*ε ≤ F (-T) i
  approx : ∀ t ∈ Icc (-T) T, ∀ i, i ≠ 5 → |G t i-Center.field k 1 0 0 (F t) i| ≤ ε
  slow : ∀ t ∈ Icc (-T) T, F t 5 ≤ F t 0 → F t 5 ≤ F t 3 → F t 5 ≤ F t 4 → -ε ≤ G t 5

theorem field_low (hk : ∀ i, 0 < k i) (X : Copy.Rows) (i : Copy.Row) (hi : i ≠ 5)
    (h : ∀ j, X i ≤ X j) : 0 ≤ Center.field k 1 0 0 X i := by
  have a j := sub_nonneg.mpr (h j)
  have e := (Critical.coeff hk).1
  have f := (Critical.coeff hk).2.1
  have y := Growth.Y_pos hk
  have p0 := hk 0
  have p1 := hk 1
  have p2 := hk 2
  have p3 := hk 3
  have p4 := hk 4
  have p7 := hk 7
  have p8 := hk 8
  have p9 := hk 9
  have p10 := hk 10
  have b0 := a 0
  have b1 := a 1
  have b2 := a 2
  have b3 := a 3
  have b4 := a 4
  have b5 := a 5
  fin_cases i <;> norm_num [Center.field] at * <;> positivity

variable {F G X Y₁ : ℝ → Copy.Rows}

theorem TimeSide.floor (h : TimeSide k T ε F G) (hk : ∀ i, 0 < k i) (pe : 0 < ε)
    (t) (ht : t ∈ Icc (-T) T) (i) : 0 ≤ F t i := by
  apply time_floor pe h.cont h.deriv h.init ?_ t ht i
  intro s hs j hj
  by_cases e : j = 5
  · subst j
    exact h.slow s hs (hj 0) (hj 3) (hj 4)
  linarith only [(abs_le.mp (h.approx s hs j e)).1,field_low hk _ j e hj]

theorem TimeSide.rows (h : TimeSide k T ε F G) (b : TimeSide k T ε X Y₁)
    (hk : ∀ i, 0 < k i) (pe : 0 < ε) (pt : 0 < T)
    (sum : ∀ t ∈ Icc (-T) T, ∀ i, F t i+X t i ≤ 2) : TimeRows k T ε F G := by
  refine ⟨pt,pe.le,h.cont,h.deriv,?_,h.approx,h.slow⟩
  intro t ht i
  exact ⟨h.floor hk pe t ht i,by linarith only [sum t ht i,b.floor hk pe t ht i]⟩

#print axioms field_low
#print axioms TimeSide.floor
#print axioms TimeSide.rows
end
end GlobalEnvZ.Crossing.Net.SlowCore

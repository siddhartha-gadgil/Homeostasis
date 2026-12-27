import NetBindingGlobal
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

def exitRate (k : Nine.Rates) (m : ℝ) := k 6+k 7+m

def speedUp (k : Nine.Rates) (m t : ℝ) : Nine.Rates :=
  ![k 0,k 1,k 2,k 3,k 4,t*k 5,k 6+(t-1)*exitRate k m,k 7,k 8,k 9,k 10]

variable {t : ℝ}

theorem scale_steady (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) (ht : 1 ≤ t) :
    (∀ i, 0 < speedUp k m t i) ∧ Growth.PositiveSteady (speedUp k m t) m E R p := by
  have h : 0 < t := by linarith
  have g : 0 ≤ t-1 := by linarith
  have u := add_pos_of_pos_of_nonneg (hk 6)
    (mul_nonneg g (add_pos (add_pos (hk 6) (hk 7)) hm).le)
  have row := hp.2 5
  norm_num [envz_field] at row
  refine ⟨?_,hp.1,?_⟩
  · intro i
    fin_cases i <;> simp [speedUp,exitRate] <;> first | exact hk _ | exact mul_pos h (hk 5) | exact u
  unfold Growth.Steady
  rw [envz_field]
  intro i
  have old := hp.2 i
  fin_cases i <;> norm_num [envz_field,speedUp,exitRate] at old ⊢ <;>
    linarith only [old,row,congrArg (fun a => t*a) row]

def scalePrices (a : Prices k p) (m : ℝ) (ht : 0 < t) : Prices (speedUp k m t) p where
  c := a.c/t
  h := a.h
  cp := div_pos a.cp ht
  hp := a.hp
  bind := by
    change a.c/t*(t*k 5)*p 3 = k 7
    rw [← a.bind]
    field_simp
  remove := a.remove

#print axioms scale_steady
end
end GlobalEnvZ.Crossing.Net

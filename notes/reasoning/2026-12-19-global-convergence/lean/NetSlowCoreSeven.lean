import NetSlowCoreGlobal
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
variable {b g d f w q t H : ℝ}
variable {P η ρ L : ℝ}
open Critical.Cut

def seven (k : Nine.Rates) : Nine.Rates :=
  ![k 0,k 1,k 2,k 3,k 4,1,1,1,1,k 9,k 10]

theorem seven_pos (hk : ∀ i, 0 < k i) : ∀ i, 0 < seven k i := by
  intro i
  fin_cases i <;> simp [seven] <;> apply hk

theorem scaled_ceiling (hk : ∀ i, 0 < k i) :
    seven k 8*ceiling (seven k) = k 8*ceiling k := by
  have h1 := hk 1
  have h3 := hk 3
  have h4 := hk 4
  have h8 := hk 8
  have h10 := hk 10
  have eq : Growth.Y (seven k) = k 8*Growth.Y k := by
    simp [Growth.Y,envzACRValue,seven]
    field_simp
  have aux (x y : ℝ) : k 8*(x+y/(k 8*(1/k 10))) = k 8*x + y/(1/k 10) := by
    field_simp
  simp only [ceiling,eq,aux]
  simp [seven,Cut.factor,Sensor.ratio,Critical.β]

theorem radius_eq (hk : ∀ i, 0 < k i) : radius (seven k) L = radius k L := by
  simp only [radius,scaled_ceiling hk]
  simp [seven]

theorem cutoff_eq (hk : ∀ i, 0 < k i) : cutoff (seven k) L = cutoff k L := by
  simp only [cutoff,lower,radius_eq hk]
  simp [JointStock.loss,seven]

theorem uniform (hk : ∀ i, 0 < k i) (pl : 0 < L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      L ≤ j 6+j 7 → ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      speed j E R < ε → j 8*capacity j E R < ε → ClassGlobal j m E R := by
  refine ⟨cutoff (seven k) L,positive (seven_pos hk) pl,?_⟩
  intro j hj eq ex E R m he hr hm hy slow small
  rw [← eq,cutoff_eq hj] at slow small
  exact global hj he hr hm hy pl ex slow small

#print axioms cutoff_eq
#print axioms uniform
end SlowCore
end
end GlobalEnvZ.Crossing.Net

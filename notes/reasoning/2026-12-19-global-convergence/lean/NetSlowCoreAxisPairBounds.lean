import NetSlowCoreAxisPairRows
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


open Critical.Copy
variable {ν δ : ℝ}

structure PairBounds (k : Nine.Rates) (p ν B r : ℝ) (z : Species) : Prop where
  pos : 0 < r
  scalar : |Copy.D k z| ≤ p*r
  diam : ∀ i j, Copy.lift k z i-Copy.lift k z j ≤ r
  sensor : ∀ i, |sensorRows ν (1/B) z i| ≤ r

variable (bnd : PairBounds k p ν B r u)
include bnd

theorem PairBounds.row (i : Copy.Row) : |Copy.lift k u i| ≤ r := by
  have z : Copy.lift k u 0 = 0 := rfl
  rw [abs_le]
  constructor <;> linarith only [bnd.diam i 0,bnd.diam 0 i,z]

theorem PairBounds.pools (sp : p ≤ 1) (tot : envzCons u = 0) :
    |mobile u| ≤ r ∧ |Cut.total u| ≤ 2*r := by
  have a : u 0+u 1+u 2+u 3+u 5+u 7 = 0 := congrFun tot 0
  have t : |Copy.T u| ≤ r := bnd.row 3
  have h : |Copy.H k u| ≤ r := bnd.row 4
  have d := bnd.scalar.trans (mul_le_of_le_one_left bnd.pos.le sp)
  have x : mobile u = -Copy.T u := by unfold mobile Copy.T; linarith only [a]
  rw [x,abs_neg]
  refine ⟨t,?_⟩
  unfold Copy.D at d
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h,abs_le.mp d]

theorem PairBounds.physical (pb : 0 < B) (pv : 0 < ν) (sv : ν ≤ 1)
    (sp : p ≤ 1) (tot : envzCons u = 0) :
    |u 0| ≤ 3*B*r ∧ |u 6| ≤ (2+B)*r := by
  have h : |1/B*u 7| ≤ r := bnd.sensor 0
  have x : |1/B*(u 0+u 7)/(1+ν)| ≤ r := bnd.sensor 1
  rw [one_div,inv_mul_eq_div,abs_div,abs_of_pos pb,div_le_iff₀ pb] at h
  rw [one_div,inv_mul_eq_div,abs_div,abs_div,abs_of_pos pb,
    abs_of_pos (by positivity : 0 < 1+ν),div_le_iff₀ (by positivity),div_le_iff₀ pb] at x
  have z := (bnd.pools sp tot).2
  unfold Cut.total at z
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [abs_le.mp h,abs_le.mp x,abs_le.mp z,
      mul_le_mul_of_nonneg_left sv (mul_pos pb bnd.pos).le]

#print axioms PairBounds.row
#print axioms PairBounds.pools
#print axioms PairBounds.physical
end
end GlobalEnvZ.Crossing.Net.SlowCore

import NetSlowCoreAxisSign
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


open Critical.Copy Critical.Copy.Center
variable {θ : ℝ}
variable {ι : ℝ}
variable (st : InteriorData k m E R θ c M v S)
include st

theorem InteriorData.demand (hm : 0 < m) (hu : u ∈ S) (i : Copy.Row)
    (at0 : Center.deficit k θ c v u i = 0) (flat : Center.speed k θ c m E R u i = 0)
    (sm : Center.deficit k θ c v u 0 ≤ (1-θ)/2) :
    1/2 < c*(u-v) 7 := by
  have eq : (1-θ)*(c*Cut.total (u-v)) = 1-θ-Center.deficit k θ c v u 0+
      Center.deficit k θ c v u 4 := by
    norm_num [Center.deficit,Center.weight,row,Copy.lift,Copy.D,Copy.H]
    ring
  have g := sub_pos.mpr st.high
  apply lt_of_mul_lt_mul_left _ g.le
  unfold Cut.total at eq
  linarith only [eq,(st.range hu 4).1,sm,mul_neg_of_pos_of_neg g (st.sign hm hu i at0 flat)]

theorem InteriorData.mobile_eq (hu : u ∈ S) :
    (1-θ)*(c*mobile (u-v)) = Center.deficit k θ c v u 3-Center.deficit k θ c v u 0 := by
  have ht : envzCons (u-v) = 0 := by rw [map_sub,st.core.totals u hu,st.totals,sub_self]
  have e : (u-v) 0+(u-v) 1+(u-v) 2+(u-v) 3+(u-v) 5+(u-v) 7 = 0 := congrFun ht 0
  simp only [Pi.sub_apply] at e
  norm_num [Center.deficit,Center.weight,row,Copy.lift,Copy.T,mobile]
  linear_combination (1-θ)*c*e

#print axioms InteriorData.demand
#print axioms InteriorData.mobile_eq
end
end GlobalEnvZ.Crossing.Net.SlowCore

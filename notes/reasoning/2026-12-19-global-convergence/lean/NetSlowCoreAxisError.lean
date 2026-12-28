import NetSlowCoreAxisData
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

theorem InteriorData.free (hu : u ∈ S) :
    (1-θ)*|c*(u-v) 6| ≤ centerCost k m := by
  have b := center_output st.pos st.growth st.core st.steady st.totals hu
    st.high.le st.high st.size.le st.bound
  rw [abs_mul,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left b (abs_nonneg c)).trans
  rw [mul_left_comm,st.scale,mul_one]

theorem InteriorData.error (budget : k 8*E*Critical.β k*centerCost k m ≤ (ε-m)*(1-θ))
    (hu : u ∈ S) (i : Copy.Row) :
    |Center.push k c v u + m*(Center.weight θ i-Center.deficit k θ c v u i)| ≤ ε := by
  have n := st.core.nonneg u hu
  have eq : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (st.core.totals u hu) 0
  have a : u 0 ≤ E := by linarith only [eq,n 1,n 2,n 3,n 5,n 7]
  have pb := (Critical.coeff st.pos).2.2.1
  have pk := st.pos 8
  have g := sub_pos.mpr st.high
  have i1 : Center.weight θ i ≤ 1 := by unfold Center.weight; split; exact st.high.le; exact le_rfl
  have r : |Center.push k c v u| ≤ ε-m := by
    unfold Center.push
    rw [mul_left_comm c,abs_mul,abs_mul (Critical.β k),abs_of_pos pb,
      abs_of_nonneg (mul_nonneg pk.le (n 0))]
    apply le_of_mul_le_mul_right _ g
    apply le_trans _ budget
    have h := mul_le_mul_of_nonneg_left (st.free hu)
      (mul_nonneg (mul_nonneg pk.le (n 0)) pb.le)
    have j := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left a pk.le) pb.le)
      ((mul_nonneg g.le (abs_nonneg _)).trans (st.free hu))
    linarith only [h,j]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg st.growth,Center.deficit,sub_sub_cancel]
  linarith only [r,mul_le_mul_of_nonneg_left ((st.norm hu i).trans i1) st.growth]

#print axioms InteriorData.free
#print axioms InteriorData.error
end
end GlobalEnvZ.Crossing.Net.SlowCore

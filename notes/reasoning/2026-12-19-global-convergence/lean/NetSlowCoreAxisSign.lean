import NetSlowCoreAxisPhysical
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

theorem InteriorData.sign (hm : 0 < m) (hu : u ∈ S) (i : Copy.Row)
    (at0 : Center.deficit k θ c v u i = 0) (flat : Center.speed k θ c m E R u i = 0) :
    c*(u-v) 6 < 0 := by
  let f := Center.deficit k θ c v u
  have z : f i = 0 := at0
  have n (j) : 0 ≤ f j := (st.range hu j).1
  have extra : 0 ≤ if i = 5 then k 5*u 4*(f 3-f 5)+k 5*v 3*(1-θ+f 4-f 5) else 0 := by
    split
    · rename_i h
      subst i
      rw [z,sub_zero,sub_zero]
      exact add_nonneg (mul_nonneg (mul_nonneg (st.pos 5).le (st.core.nonneg u hu 4)) (n 3))
        (mul_nonneg (mul_pos (st.pos 5) (st.steady.1 3)).le
          (add_nonneg (sub_pos.mpr st.high).le (n 4)))
    exact le_rfl
  have fn : 0 ≤ Center.field k θ 0 0 f i := by
    obtain ⟨ha,hτ,_⟩ := Critical.coeff st.pos
    have h0 := st.pos 0
    have h1 := st.pos 1
    have h2 := st.pos 2
    have h3 := st.pos 3
    have h4 := st.pos 4
    have h6 := st.pos 6
    have h7 := st.pos 7
    have h8 := st.pos 8
    have h9 := st.pos 9
    have h10 := st.pos 10
    have ht := st.low
    have hY := Growth.Y_pos st.pos
    have b0 := n 0
    have b1 := n 1
    have b2 := n 2
    have b3 := n 3
    have b4 := n 4
    have b5 := n 5
    fin_cases i <;> norm_num at z <;> norm_num [Center.field,z] <;> positivity
  by_contra! h
  have push : 0 ≤ Center.push k c v u := by
    unfold Center.push
    rw [mul_left_comm c]
    exact mul_nonneg (mul_nonneg (st.pos 8).le (st.core.nonneg u hu 0))
      (mul_nonneg (Critical.coeff st.pos).2.2.1.le h)
  have eq := st.eqn hu i
  dsimp only at eq
  unfold f at fn extra
  linarith only [flat,eq,fn,extra,push,mul_pos hm (Center.weight_pos st.low i),
    congrArg (fun x => m*x) at0]

#print axioms InteriorData.sign
end
end GlobalEnvZ.Crossing.Net.SlowCore

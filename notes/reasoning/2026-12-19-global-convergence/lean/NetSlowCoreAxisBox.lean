import NetSlowCoreAxisError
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

theorem InteriorData.range (hu : u ∈ S) (i : Copy.Row) :
    0 ≤ Center.deficit k θ c v u i ∧ Center.deficit k θ c v u i ≤ 2*Center.weight θ i := by
  unfold Center.deficit
  constructor <;> linarith only [abs_le.mp (st.norm hu i)]

theorem InteriorData.box (cap : ∀ u ∈ S, u 0 ≤ Q) (budget : k 8*Q*Critical.β k*centerCost k m ≤ (ε-m)*(1-θ)) (pe : 0 ≤ ε) :
    Center.Box k θ ε S (Center.deficit k θ c v) (Center.speed k θ c m E R) := by
  refine ⟨st.low.le,st.high.le,pe,st.core.compact,?_,?_,?_,?_⟩
  · intro j
    fin_cases j <;> norm_num [Center.deficit,row,Copy.D,Copy.lift,Copy.H,Copy.A,Copy.Z,Copy.T,
      Cut.total] <;> fun_prop
  · intro z hz
    obtain ⟨y,hy,mem,dy⟩ := st.core.lift z hz
    refine ⟨y,hy,mem,?_⟩
    intro j
    have h := Center.deriv k θ j ((dy 0).sub_const v)
    rw [hy] at h
    exact (h.const_mul c).const_sub _
  · intro z hz j
    have b : Center.weight θ j ≤ 1 := by unfold Center.weight; split; exact st.high.le; exact le_rfl
    exact ⟨(st.range hz j).1, (st.range hz j).2.trans (by linarith only [b])⟩
  intro z hz j hj
  have h := st.eqn hz j
  simp only [hj,ite_false,add_zero] at h
  rw [h,add_assoc,add_sub_cancel_left]
  exact st.error cap budget hz j

theorem InteriorData.slow (cap : ∀ u ∈ S, u 0 ≤ Q) (budget : k 8*Q*Critical.β k*centerCost k m ≤ (ε-m)*(1-θ))
    (hu : u ∈ S) :
    let f := Center.deficit k θ c v u
    f 5 ≤ f 0 → f 5 ≤ f 3 → f 5 ≤ 1-θ → -ε ≤ Center.speed k θ c m E R u 5 := by
  intro f a b p
  have h := st.eqn hu 5
  simp only [ite_true] at h
  have u1 := mul_nonneg (st.pos 6).le (sub_nonneg.mpr a)
  have u2 := mul_nonneg (mul_nonneg (st.pos 5).le (st.core.nonneg u hu 4)) (sub_nonneg.mpr b)
  have u3 := mul_nonneg (mul_pos (st.pos 5) (st.steady.1 3)).le
    (sub_nonneg.mpr (p.trans (le_add_of_nonneg_right (st.range hu 4).1)))
  have e : 0 ≤ Center.field k θ 0 0 f 5 := by simpa [Center.field] using u1
  unfold f at *
  linarith only [h,e,u2,u3,(abs_le.mp (st.error cap budget hu 5)).1]

#print axioms InteriorData.range
#print axioms InteriorData.box
#print axioms InteriorData.slow
end
end GlobalEnvZ.Crossing.Net.SlowCore

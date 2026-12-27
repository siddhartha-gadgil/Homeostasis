import NetProfileNeighborhood
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile

theorem scale_check {e o l d r y : ℝ} {b : Weights} (hs : 0 < s)
    (h : check p b e (delivery p o) (supply p o) l d r y) :
    check (s • p) b e (delivery (s • p) o) (supply (s • p) o) l d (s*r) (s*y) := by
  have j : delivery (s • p) o = delivery p o := by
    simp [delivery]
    rw [show s*p 6+s*p 7+o*(s*p 7) = s*(p 6+p 7+o*p 7) by ring]
    exact mul_div_mul_left _ _ hs.ne'
  have f : supply (s • p) o = supply p o := by
    simp [supply]
    rw [show s*p 6+s*p 7+o*(s*p 7)+s*p 3+s*p 5 = s*(p 6+p 7+o*p 7+p 3+p 5) by ring]
    exact mul_div_mul_left _ _ hs.ne'
  rw [j,f]
  simp only [check,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hs.ne',
    show s*p 0+(1-l)*(s*p 7) = s*(p 0+(1-l)*p 7) by ring,
    show ∀ a v w : ℝ, a/(s*v)*(s*w) = a/v*w by
      intro a v w; rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_left_comm,
        mul_div_mul_left _ _ hs.ne']]
  exact h

theorem scale_test {e : ℝ} {b : Weights} (hs : 0 < s) (h : test p R e b) :
    test (s • p) (s*R) e b := by
  intro o ho l hl d hd z hz
  specialize h o ho l hl d hd
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl
  · simpa using scale_check hs (h (0,0) (by simp))
  · simpa using scale_check hs (h (R,0) (by simp))
  simpa using scale_check hs (h (0,R) (by simp))

#print axioms scale_check
#print axioms scale_test
end Profile
end
end GlobalEnvZ.Crossing.Net

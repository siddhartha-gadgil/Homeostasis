import VariationAreaShift
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Transverse
variable (q : Model k E R (region m E R))

def base (μ : Measure (sectionSet k m E R S)) := (fun u => u.val.1) '' μ.support

theorem independent {u : Pair} (hu : u ∈ sectionSet k m E R S) :
    transversePair k m E R u := by
  refine ⟨hu.2.2.1,fun c e => ?_⟩
  have zero : ∑ i, (u.2 i)^2 = 0 := by
    calc
      _ = c * ∑ i, velocity k m E R u.1 i * u.2 i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [sq,← mul_assoc]
        exact congrArg (fun y : Species => y i * u.2 i) e
      _ = 0 := by rw [hu.2.2.2,mul_zero]
  have z : u.2 = 0 := by
    funext j
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg _)).mp zero j (Finset.mem_univ _))
  have one := hu.2.1
  rw [z,norm_zero] at one
  exact zero_ne_one one

theorem carried (hm : 0 < m) (h : invariant k m E R S)
    {u : Pair} (hu : u ∈ sectionSet k m E R S) (t c : ℝ) :
    q.push t u.1 u.2 ≠ c • velocity k m E R (q.move t u.1) := by
  intro eq
  have back := congrArg (q.push (-t) (q.move t u.1)) eq
  rw [map_smul,q.push_velocity hm h (q.physical hm h hu.1 t).1,
    ← ContinuousLinearMap.comp_apply,← q.push_add,← q.move_add,neg_add_cancel,q.push_zero,
    ContinuousLinearMap.id_apply,show q.move 0 u.1 = u.1 by simp [Model.move]] at back
  exact (independent hu).2 c back

def weight (k : Nine.Rates) (m E R : ℝ) (w : Species → ℝ) (u : Pair) :=
  w u.1 * ‖minor (velocity k m E R u.1) u.2‖^2

theorem weight_test {w : Species → ℝ} (cw : Continuous w) :
    AreaTest k m E R (weight k m E R w) ∧ quadratic (weight k m E R w) := by
  have cv := (Sensor.smooth_velocity k m E R).continuous
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · apply (cw.comp continuous_fst).mul
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    unfold minor
    exact (((continuous_apply i).comp (cv.comp continuous_fst)).mul
      ((continuous_apply j).comp continuous_snd)).sub
      (((continuous_apply j).comp (cv.comp continuous_fst)).mul
      ((continuous_apply i).comp continuous_snd))
  · intro x
    have z : minor (velocity k m E R x) 0 = 0 := by ext i j; simp [minor]
    simp [weight,z]
  · intro x v c
    have e : minor (velocity k m E R x) (v-c • velocity k m E R x) =
        minor (velocity k m E R x) v := by ext i j; simp [minor]; ring
    simp only [weight,e]
  intro x v r
  have e : minor (velocity k m E R x) (r • v) = r • minor (velocity k m E R x) v := by
    ext i j; simp [minor]; ring
  simp only [weight,e,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring
end Transverse
end
end GlobalEnvZ.Variation

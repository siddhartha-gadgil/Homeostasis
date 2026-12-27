import VariationTiming
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Transverse
variable (q : Model k E R (region m E R))

def score (k : Nine.Rates) (m E R : ℝ) (u : Pair) :=
  (read (velocity k m E R u.1) u.2 5)^2 + (read (velocity k m E R u.1) u.2 7)^2

theorem score_test :
    AreaTest k m E R (score k m E R) ∧ quadratic (score k m E R) := by
  have cv := (Sensor.smooth_velocity k m E R).continuous
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · unfold score read Total.output
    fun_prop
  · intro x
    simp [score,read,Total.output]
  · intro x w c
    have e (i : Fin 8) : read (velocity k m E R x) (w - c • velocity k m E R x) i =
        read (velocity k m E R x) w i := by
      simp only [read,Total.output,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
    simp only [score,e]
  intro x w c
  have e (i : Fin 8) : read (velocity k m E R x) (c • w) i =
      c * read (velocity k m E R x) w i := by
    simp only [read,Total.output,Pi.smul_apply,smul_eq_mul]; ring
  simp only [score,e,mul_pow,mul_add]

theorem detected (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) {u : Pair} (hu : u ∈ sectionSet k m E R S)
    (nz : Total.output (velocity k m E R u.1) ≠ 0) :
    ∃ᶠ t in 𝓝 (0:ℝ), 0 < score k m E R (q.tangentFlow t u) := by
  let x := fun t => q.move t u.1
  let f := fun t => velocity k m E R (x t)
  let w := fun t => q.push t u.1 u.2
  have p := q.physical hm h hu.1
  have df (t) : HasDerivAt f (fderiv ℝ (velocity k m E R) (x t) (f t)) t :=
    ((Sensor.smooth_velocity k m E R).differentiable (by norm_num) (x t)).hasFDerivAt.comp_hasDerivAt
      t (p t).2
  have e : f 0 = velocity k m E R u.1 := by simp [f,x,Model.move]
  have z : w 0 = u.2 := by simp [w]
  have mf : envzCons (f 0) = 0 := by rw [e,Projection.velocity_mass,h.1.totals _ hu.1,sub_self,smul_zero]
  intro bad
  have hide : ∀ᶠ t in 𝓝 (0:ℝ), read (f t) (w t) 5 = 0 ∧ read (f t) (w t) 7 = 0 := by
    filter_upwards [bad] with t ht
    change ¬ 0 < (read (f t) (w t) 5)^2 + (read (f t) (w t) 7)^2 at ht
    exact ⟨by nlinarith [sq_nonneg (read (f t) (w t) 7)],by nlinarith [sq_nonneg (read (f t) (w t) 5)]⟩
  obtain ⟨c,b⟩ := timing hk (fun t => positive hk hm he hr h.1 _ (p t).1 6)
    mf (z ▸ hu.2.2.1 : envzCons (w 0) = 0) df (fun t => q.push_deriv hm h hu.1 t u.2)
      (by rwa [e]) hide
  rw [e,z] at b
  exact (independent hu).2 c b

#print axioms detected
end Transverse
end
end GlobalEnvZ.Variation

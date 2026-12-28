import NetSlowCoreBoundaryRestLine
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Eight
open MeasureTheory Sensor
variable {D : Set Robust.Params} {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
  {φ : ℝ → C(pool E R,pool E R)}

theorem cost_cont (i : Fin 8) (a : ℝ) : Continuous (cost (E := E) (R := R) i a) :=
  (((continuous_apply i).comp continuous_subtypeVal).sub continuous_const).pow 2

theorem mean_min (μ : Measure (pool E R)) [IsProbabilityMeasure μ] (i : Fin 8) (a : ℝ) :
    variance μ i ≤ ∫ x, cost i a x ∂μ := by
  let := isCompact_iff_compactSpace.mp (pool_compact E R)
  let b := ∫ x : pool E R, x.val i ∂μ
  have c : Continuous (fun x : pool E R => x.val i) := (continuous_apply i).comp continuous_subtypeVal
  have u := (cost_cont (E := E) (R := R) i b).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have v := c.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have eq : cost (E := E) (R := R) i a =
      fun x => cost i b x + 2*(b-a)*x.val i + (a^2-b^2) := by
    funext x
    unfold cost
    ring
  have t : Integrable (fun x => cost i b x + 2*(b-a)*x.val i) μ := u.add (v.const_mul _)
  rw [eq,integral_add t (integrable_const _),
    integral_add u (v.const_mul _),integral_const_mul,integral_const]
  simp only [probReal_univ,one_smul]
  change (∫ x, cost i b x ∂μ) ≤ (∫ x, cost i b x ∂μ) + 2*(b-a)*b + (a^2-b^2)
  linarith only [sq_nonneg (a-b)]

theorem estimate {M K a b x y z w : ℝ} (hk : 0 ≤ K)
    (hx : |x-y| ≤ M) (hz : |z-w| ≤ M) (ha : |a| ≤ K) :
    (x-(y+a*(b-w)))^2 ≤ 2*K^2*(z-b)^2+2*((1+K)*M)^2 := by
  have e : |x-y-a*(z-w)| ≤ (1+K)*M := by
    rw [add_mul,one_mul]
    refine (abs_sub _ _).trans (add_le_add hx ?_)
    rw [abs_mul]
    exact mul_le_mul ha hz (abs_nonneg _) hk
  have f := pow_le_pow_left₀ (abs_nonneg _) e 2
  have g := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at f g
  linarith only [f,mul_le_mul_of_nonneg_right g (sq_nonneg (z-b)),
    sq_nonneg (x-y-a*(z-w)-a*(z-b))]

end Eight
#print axioms Eight.mean_min
#print axioms Eight.estimate
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

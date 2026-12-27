import VariationRead
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Transverse

theorem timing (hk : ∀ i, 0 < k i)
    {x f w : ℝ → Species} (pos : ∀ t, 0 < x t 6)
    (mf : envzCons (f 0) = 0) (mw : envzCons (w 0) = 0)
    (df : ∀ t, HasDerivAt f (fderiv ℝ (velocity k m E R) (x t) (f t)) t)
    (dw : ∀ t, HasDerivAt w (fderiv ℝ (velocity k m E R) (x t) (w t)) t)
    (nz : Total.output (f 0) ≠ 0)
    (hide : ∀ᶠ t in 𝓝 (0:ℝ), read (f t) (w t) 5 = 0 ∧ read (f t) (w t) 7 = 0) :
    ∃ c : ℝ, w 0 = c • f 0 := by
  let c := fun t => Total.output (w t) / Total.output (f t)
  let v := fun t => w t - c t • f t
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), Total.output (f t) ≠ 0 :=
    (Flat.total.deriv (df 0)).continuousAt.eventually_ne nz
  have dc : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt c 0 t := by
    filter_upwards [ev,hide] with t nt ht
    have e := (Flat.total.deriv (dw t)).div (Flat.total.deriv (df t)) nt
    change HasDerivAt c ((Total.output _ * Total.output (f t) -
      Total.output (w t) * Total.output _) / _) t at e
    rw [pooled,pooled,show (k 7 * w t 5 - k 10 * w t 7 - m * Total.output (w t)) *
      Total.output (f t) - Total.output (w t) *
      (k 7 * f t 5 - k 10 * f t 7 - m * Total.output (f t)) = 0 by
        unfold read at ht
        linear_combination k 7 * ht.1 - k 10 * ht.2,zero_div] at e
    exact e
  have d : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt v (fderiv ℝ (velocity k m E R) (x t) (v t)) t := by
    filter_upwards [dc] with t dt
    have e := (dw t).sub (dt.smul (df t))
    simp only [zero_smul,add_zero] at e
    unfold v
    rw [map_sub,map_smul]
    exact e
  have vanish : ∀ᶠ t in 𝓝 (0:ℝ), v t 5 = 0 ∧ v t 6 = 0 ∧ v t 7 = 0 := by
    filter_upwards [ev,hide] with t nt ht
    have z (i : Fin 8) (b : read (f t) (w t) i = 0) : v t i = 0 := by
      simp only [v,c,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero,div_mul_eq_mul_div,
        eq_div_iff nt]
      unfold read at b
      linarith only [b]
    have e : Total.output (v t) = 0 := by
      change w t 6 - c t * f t 6 + (w t 7 - c t * f t 7) = 0
      have b : c t * Total.output (f t) = Total.output (w t) := div_mul_cancel₀ _ nt
      unfold Total.output at b
      linarith only [b]
    exact ⟨z 5 ht.1,by simpa [Total.output,z 7 ht.2] using e,z 7 ht.2⟩
  have mass : envzCons (v 0) = 0 := by simp [v,map_sub,map_smul,mw,mf]
  exact ⟨c 0,sub_eq_zero.mp (hidden_zero hk pos mass d vanish)⟩

#print axioms timing
end Transverse
end
end GlobalEnvZ.Variation

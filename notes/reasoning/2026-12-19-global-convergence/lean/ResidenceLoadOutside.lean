import ResidenceLoadFamily
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem large_outside {n : ℝ} (hn : 26 ≤ n) :
    let k := largeRates n
    n < Sensor.ratio k ∧ (k 9+k 10)*delay k < 1 ∧
      ¬ removalTest k 1 1 (4*n) (1/4) ∧ ¬ 16*largeState n 7 ≤ largeState n 0 := by
  have np : 0 < n := by linarith
  have h : 0 < n-0.01 := by linarith
  refine ⟨?_,?_,?_,by norm_num [largeState]⟩
  · norm_num [Sensor.ratio,largeRates]
    field_simp
    nlinarith only [sq_nonneg n,hn]
  · norm_num [delay,largeRates]
    field_simp
    linarith only [hn,sq_nonneg n,pow_pos np 3]
  · intro test
    have ub := le_trans (le_add_of_nonneg_left (show 0 ≤
        (loadRate 1 1 (4*n) (1/4)+largeRates n 8*(1/4*(4*n))*
          ((largeRates n 10+loadRate 1 1 (4*n) (1/4))/(largeRates n 9+largeRates n 10)))/
          largeRates n 0 from by
            simp [largeRates,loadRate]
            positivity)) test
    norm_num [largeRates,loadRate] at ub
    linarith only [hn,ub]

#print axioms large_outside
end
end GlobalEnvZ.Residence

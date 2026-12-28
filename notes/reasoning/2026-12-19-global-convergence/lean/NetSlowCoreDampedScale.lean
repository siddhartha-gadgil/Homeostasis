import NetSlowCoreDampedGap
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



def dampShape (k : Nine.Rates) (m s p r : ℝ) : DampShape :=
  ![1/k 0,k 1/k 0/k 2,k 1/k 0*(k 3/k 2)/k 4,k 1/k 0,k 1/k 0*(k 3/k 2),s,p,m,r]

set_option maxHeartbeats 1600000 in
theorem shape_scale (hk : ∀ i, 0 < k i) (m s p r : ℝ) (w : Species) :
    let j := dampShape k m s p r
    weight3 k*shapeEnergy j w = dampEnergy k s r w ∧
    weight3 k*shapeLoss j w = dampControl k m s p w ∧
    weight3 k*shapeForce j w = response k w := by
  intro j
  have a := hk 0
  have c := hk 2
  have f := hk 4
  simp [j,dampShape,weight3,shapeEnergy,shapeLoss,shapeForce,dampEnergy,dampControl,
    response,chain,loss3]
  constructor
  · field_simp
    ring
  constructor <;> field_simp
  ring

theorem shape_estimate (hk : ∀ i, 0 < k i)
    (est : dampControl k m s p w ≤ (|response k w|+weight3 k*s)*ε+weight3 k*((2+C)*d))
    (small : (2+C)*d ≤ ε) (r : ℝ) :
    let j := dampShape k m s p r
    shapeLoss j w ≤ (|shapeForce j w|+j 5)*ε+ε := by
  intro j
  have pos : 0 < weight3 k := mul_pos (mul_pos (hk 0) (hk 2)) (hk 4)
  obtain ⟨_,loss,force⟩ := shape_scale hk m s p r w
  have eq : weight3 k*|shapeForce j w| = |response k w| := by
    rw [← force,abs_mul,abs_of_pos pos]
  apply le_of_mul_le_mul_left _ pos
  change weight3 k*shapeLoss j w ≤ weight3 k*((|shapeForce j w|+s)*ε+ε)
  rw [loss,mul_add,← mul_assoc,mul_add,eq]
  exact est.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left small pos.le))

#print axioms shape_estimate

end
end GlobalEnvZ.Crossing.Net.SlowCore

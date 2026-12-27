import NetJointStockMinimum
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointStock

open Critical Critical.Cut WeakCapture
variable {b g d f l : ℝ}
theorem output {P q : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (bound : ∀ S, Core k m E R S → ∀ z ∈ S, k 7*z 5 ≤ P)
    (pf : 0 < f) (pq : 0 < q) (one : q ≤ 1) (cap : (k 1+k 2+1)*((k 0+1)*q + loss k*(k 8*P)) ≤ k 8*k 1*(m*E))
    (hp : Growth.PositiveSteady k m E R p)
    (small : (1+k 9/k 10)*(2*f+1)*(k 8*P) ≤ q) : k 8*p 6*(2*f+1) ≤ 1 := by
  have tp := Critical.equilibrium_totals hm _ hp.2
  have hs : Core k m E R {p} := by
    refine ⟨isCompact_singleton,by simpa,?_,?_⟩
    · rintro z (rfl : z = p) i
      exact (hp.1 i).le
    rintro z (rfl : z = p)
    refine ⟨fun _ => z,rfl,fun _ => rfl,?_⟩
    intro t
    rw [show velocity k m E R z = 0 from funext hp.2]
    exact hasDerivAt_const _ _
  have rem := JointStock.supply hk hm one cap hs (bound _ hs) (show p ∈ ({p} : Set Species) from rfl)
  have h := Dose.balances hp
  have j := bound _ hs p (show p ∈ ({p} : Set Species) from rfl)
  have e : k 10*p 7 ≤ P := by
    linarith only [j,h.output,mul_pos hm (hp.1 6),mul_pos hm (hp.1 7)]
  have h9 := hk 9
  have h10 := hk 10
  have qy : q*p 6 ≤ (1+k 9/k 10)*P := by
    apply (mul_le_mul_of_nonneg_right rem (hp.1 6).le).trans
    have z := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ k 9/k 10)
    rw [show k 9/k 10*(k 10*p 7) = k 9*p 7 by field_simp] at z
    linarith only [j,h.output,h.phosphatase,z]
  apply le_of_mul_le_mul_left _ pq
  linarith only [small,mul_le_mul_of_nonneg_right qy
    (mul_pos (hk 8) (by positivity : 0 < 2*f+1)).le]

#print axioms output
end JointStock
end
end GlobalEnvZ.Crossing.Net

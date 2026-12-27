import NetProfileRates
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile

def chargeC (k : Nine.Rates) (p : Species) := k 7/(k 5*p 3)
def chargeH (k : Nine.Rates) (p : Species) (m e : ℝ) := m*e/(k 8*p 0)

theorem charges (hk : ∀ i, 0 < k i) (hp : Growth.PositiveSteady k m E R p) (e : ℝ) :
    chargeC k p*k 5 = k 7/p 3 ∧
    chargeC k p*(k 6+k 7+m) = k 7*(p 4/p 5) ∧
    chargeH k p m e*k 8 = m*e/p 0 ∧
    chargeH k p m e*(k 9+k 10+m) = m*e*(p 6/p 7) := by
  have c := hp.2 5
  have h := hp.2 7
  norm_num [envz_field] at c h
  have b := hk 5
  have a := hk 8
  have p3 := hp.1 3
  have p5 := hp.1 5
  have p0 := hp.1 0
  have p7 := hp.1 7
  unfold chargeC chargeH
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp
  all_goals linarith only [c,h,congrArg (fun v => k 7*v) c,congrArg (fun v => m*e*v) h]

theorem mismatch {e o : ℝ} (hm : 0 < m) (ho : 0 < o) (cap : o/m ≤ 2*e) (H P : ℝ) :
    (m*e-o)*H*P ≤ m/2*P^2 + m*e^2/2*H^2 := by
  have up := (div_le_iff₀ hm).mp cap
  rcases le_total 0 (H*P) with g|g
  · linarith only [mul_nonneg ho.le g,mul_nonneg hm.le (sq_nonneg (P-e*H))]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr up) g,
    mul_nonneg hm.le (sq_nonneg (P+e*H))]

#print axioms charges
#print axioms mismatch
end Profile
end
end GlobalEnvZ.Crossing.Net

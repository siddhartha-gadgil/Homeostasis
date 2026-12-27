import NetAllCaptureSupply
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace AllCapture
open Coupled Coupled.Wide Profile Cube Partition
open Critical Critical.Cut
variable {b g d f l : ℝ}

def fee (k : Nine.Rates) (R f : ℝ) := (1+k 9/k 10)*R*k 8*(2*f+1)

theorem output {q : ℝ} (hk : ∀ i, 0 < k i) (hr : 0 < R) (hm : 0 < m)
    (pf : 0 < f) (pq : 0 < q) (one : q ≤ 1) (cap : q*cost k R ≤ k 8*k 1*(m*E))
    (hp : Growth.PositiveSteady k m E R p)
    (small : fee k R f*(k 5*E) ≤ q) : k 8*p 6*(2*f+1) ≤ 1 := by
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
  have rem := supply hk hr hm one cap hs (show p ∈ ({p} : Set Species) from rfl)
  have a : p 0+p 1+p 2+p 3+p 5+p 7 = E := congrFun tp 0
  have u : p 4+p 5+p 6+p 7 = R := congrFun tp 1
  have h := Dose.balances hp
  have j : k 7*p 5 ≤ k 5*E*R := by
    have h3 : p 3 ≤ E := by linarith [hp.1 0,hp.1 1,hp.1 2,hp.1 5,hp.1 7]
    have h4 : p 4 ≤ R := by linarith [hp.1 5,hp.1 6,hp.1 7]
    apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left h3 (hk 5).le) h4
      (hp.1 4).le (mul_pos (hk 5) ((hp.1 3).trans_le h3)).le)
    linarith only [h.kinase,mul_pos (hk 6) (hp.1 5),mul_pos hm (hp.1 5)]
  have e : k 10*p 7 ≤ k 5*E*R := by
    linarith only [j,h.output,mul_pos hm (hp.1 6),mul_pos hm (hp.1 7)]
  have h9 := hk 9
  have h10 := hk 10
  have qy : q*p 6 ≤ (1+k 9/k 10)*(k 5*E*R) := by
    apply (mul_le_mul_of_nonneg_right rem (hp.1 6).le).trans
    have z := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ k 9/k 10)
    rw [show k 9/k 10*(k 10*p 7) = k 9*p 7 by field_simp] at z
    linarith only [j,h.output,h.phosphatase,z]
  apply le_of_mul_le_mul_left _ pq
  unfold fee at small
  linarith only [small,mul_le_mul_of_nonneg_right qy
    (mul_pos (hk 8) (by positivity : 0 < 2*f+1)).le]

#print axioms output
end AllCapture
end
end GlobalEnvZ.Crossing.Net

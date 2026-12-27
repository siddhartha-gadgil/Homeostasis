import NetCells
import AreaPhysical
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}

theorem physical (hm : 0 < m) (he : 0 < E) (band : Band (m⁻¹ • k) n)
    (ab : n*E ≤ R) : Robust.good (k,m,E,R) := by
  obtain ⟨p,hp,s⟩ := whole band he ab
  have h := scale_field m⁻¹ k m E R p
  rw [inv_mul_cancel₀ hm.ne',show velocity (m⁻¹ • k) 1 E R p = 0 from funext hp.2] at h
  have e : velocity k m E R p = 0 :=
    (smul_eq_zero.mp h.symm).resolve_left (inv_ne_zero hm.ne')
  refine ⟨p,⟨hp.1,fun i => congrFun e i⟩,scale_stability (inv_pos.mpr hm) ?_⟩
  rwa [inv_mul_cancel₀ hm.ne']

theorem prediction (hm : 0 < m) (he : 0 < E) (band : Band (m⁻¹ • k) n)
    (lb : 1/5 ≤ (m⁻¹ • k) 1) (lo : 32 ≤ n) (hi : n ≤ 65/2) (ra : 35*E ≤ R) (rb : R ≤ 176/5*E)
    (assoc : 20*m ≤ k 5*E) :
    Robust.good (k,m,E,R) ∧ ∀ p, Growth.PositiveSteady k m E R p →
      24/100*R ≤ V p ∧ V p ≤ 30/100*R ∧
      2/3*(k 8*E/m)*p 0 ≤ p 7 ∧ p 7 ≤ 6/5*(k 8*E/m)*p 0 := by
  refine ⟨physical hm he band ((mul_le_mul_of_nonneg_right (by linarith : n ≤ 35) he.le).trans ra),?_⟩
  intro p hp
  have l : 20 ≤ (m⁻¹ • k) 5*E := by
    change 20 ≤ m⁻¹*k 5*E
    rw [mul_assoc,← div_eq_inv_mul]
    exact (le_div_iff₀ hm).mpr assoc
  have h := scale_field m⁻¹ k m E R p
  rw [inv_mul_cancel₀ hm.ne',show velocity k m E R p = 0 from funext hp.2,smul_zero] at h
  rw [show k 8*E/m = (m⁻¹ • k) 8*E by rw [div_eq_inv_mul,← mul_assoc]; rfl]
  exact cells band lb lo hi he ra rb l ⟨hp.1,fun i => congrFun h i⟩

#print axioms prediction
end Wide
#print axioms Wide.physical
end
end GlobalEnvZ.Crossing.Net

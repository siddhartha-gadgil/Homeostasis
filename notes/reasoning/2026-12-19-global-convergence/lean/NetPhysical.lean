import NetCells
import AreaPhysical
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}

theorem throughput (hm : 0 < m) (he : 0 < E) (band : Region (m⁻¹ • k) n)
    (ab : Supply (m⁻¹ • k) n E R) : Robust.good (k,m,E,R) := by
  obtain ⟨p,hp,s⟩ := whole band he ab
  have h := scale_field m⁻¹ k m E R p
  rw [inv_mul_cancel₀ hm.ne',show velocity (m⁻¹ • k) 1 E R p = 0 from funext hp.2] at h
  have e : velocity k m E R p = 0 :=
    (smul_eq_zero.mp h.symm).resolve_left (inv_ne_zero hm.ne')
  refine ⟨p,⟨hp.1,fun i => congrFun e i⟩,scale_stability (inv_pos.mpr hm) ?_⟩
  rwa [inv_mul_cancel₀ hm.ne']

theorem physical (hm : 0 < m) (he : 0 < E) (band : Band (m⁻¹ • k) n)
    (ab : n*E ≤ R) : Robust.good (k,m,E,R) :=
  throughput hm he band.toRegion (supply_of_band band he ab)

#print axioms throughput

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


theorem upstream (hm : 0 < m) (he : 0 < E) (band : Region (m⁻¹ • k) n)
    (ab : 8/3*(n+1)*E ≤ R) : Robust.good (k,m,E,R) := by
  apply throughput hm he band
  let h := m⁻¹ • k
  have pn : 0 < n := by linarith [band.big]
  have pc : 0 < h 2 := band.pos 2
  have pd : 0 < h 3 := band.pos 3
  have pf : 0 < h 4 := band.pos 4
  have j : h 7 = n := band.j
  have t : 1/n ≤ cycle h := by
    rw [cycle,j]
    exact le_add_of_nonneg_left (by positivity)
  have hr : 0 < R := lt_of_lt_of_le (by positivity) ab
  change (1+1/n)*E ≤ 3/8*cycle h*R
  linarith only [mul_le_mul_of_nonneg_right t hr.le,
    mul_le_mul_of_nonneg_left ab (one_div_pos.mpr pn).le,
    congrArg (fun s => s*E) (one_div_mul_cancel pn.ne')]

theorem abundance (hm : 0 < m) (he : 0 < E) (band : Region (m⁻¹ • k) n)
    (ab : 8/3*(m⁻¹ • k) 4*E ≤ R) : Robust.good (k,m,E,R) := by
  apply throughput hm he band
  let h := m⁻¹ • k
  have pn : 0 < n := by linarith [band.big]
  have pc : 0 < h 2 := band.pos 2
  have pd : 0 < h 3 := band.pos 3
  have pf : 0 < h 4 := band.pos 4
  have j : h 7 = n := band.j
  have lo : 1 ≤ h 4 := by
    have s : n ≤ 10*h 4 := band.speed
    linarith [band.big]
  have hi : 8/3*E ≤ R := by
    change 8/3*h 4*E ≤ R at ab
    linarith only [ab,mul_le_mul_of_nonneg_right lo he.le]
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hi
  have t : 1/h 4+1/n ≤ cycle h := by
    rw [cycle,j]
    exact add_le_add_left (le_add_of_nonneg_left (by positivity)) _
  change (1+1/n)*E ≤ 3/8*cycle h*R
  change 8/3*h 4*E ≤ R at ab
  linarith only [mul_le_mul_of_nonneg_right t hr.le,
    mul_le_mul_of_nonneg_left ab (one_div_pos.mpr pf).le,
    mul_le_mul_of_nonneg_left hi (one_div_pos.mpr pn).le,
    congrArg (fun s => s*E) (one_div_mul_cancel pf.ne')]

#print axioms abundance

theorem slow_phosphorylation (hm : 0 < m) (he : 0 < E)
    (band : Region (m⁻¹ • k) n) (hi : n ≤ 38) (slow : 2*(m⁻¹ • k) 4 ≤ n)
    (ab : 35*E ≤ R) : Robust.good (k,m,E,R) := by
  apply throughput hm he band
  let h := m⁻¹ • k
  have pn : 0 < n := by linarith [band.big]
  have pc : 0 < h 2 := band.pos 2
  have pd : 0 < h 3 := band.pos 3
  have pf : 0 < h 4 := band.pos 4
  have j : h 7 = n := band.j
  have t : 3 ≤ n*cycle h := by
    rw [cycle,j]
    have f : 2 ≤ n*(1/h 4) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ pf]
      exact slow
    linarith only [f,one_div_mul_cancel pn.ne',
      show 0 ≤ n*((h 3+h 4)/(h 2*h 4)) by positivity]
  have hr : 0 < R := lt_of_lt_of_le (by positivity) ab
  change (1+1/n)*E ≤ 3/8*cycle h*R
  apply le_of_mul_le_mul_left _ pn
  linarith only [mul_le_mul_of_nonneg_right t hr.le,ab,he,
    mul_le_mul_of_nonneg_right hi he.le,congrArg (fun s => s*E) (one_div_mul_cancel pn.ne')]

#print axioms slow_phosphorylation
#print axioms upstream

#print axioms prediction
end Wide
#print axioms Wide.physical
end
end GlobalEnvZ.Crossing.Net

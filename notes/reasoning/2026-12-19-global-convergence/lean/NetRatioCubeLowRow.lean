import NetRatioCubeLowFees
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace RatioCube
open Coupled Coupled.Wide Profile Cube
set_option maxHeartbeats 2000000 in
theorem slow_row {L : ℝ} (hl : 1 ≤ L) (hk : ∀ i, 0 < k i) (hm : 0 < m) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • base L))
    (ho : k 10 ≤ 80*(m*L)) (hx : x ∈ pool E R) :
    let z := x-s • base L
    let v := velocity k m E R x
    24000*(m*L)/(k 0+m)*(X z*X v)+88*(1-atp k m)*(Y z*Y v)+39*(U z*U v)+
      cc m (m*L) (k 10)*(1-damp L (slow k m))*(z 5*v 5)+
      ch m (m*L) (k 10)*(1-damp L (off k m))*(z 7*v 7)+
      1/L*(V z*V v)+m/2/L*(V z*V z) ≤ 0 := by
  intro z v
  have pl : 0 < L := by linarith
  have pp : ∀ j, 0 < base L j := fun j => pos_of_mul_pos_right
    (show 0 < s*base L j from hp.1 j) hs.le
  have rx : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
  have rp : amount (s • base L) = R := congrFun (Critical.equilibrium_totals hm _ hp.2) 1
  have eq : 800*L*s = R := by rw [← rp]; simp [amount,base]; ring
  have nn : ∀ j, 0 ≤ x j := hx.1
  have le : x 4/s/L+x 6/s/L ≤ 800 := by
    rw [← add_div,← add_div,div_le_iff₀ pl,div_le_iff₀ hs,eq]
    linarith only [rx,nn 5,nn 7]
  obtain ⟨_,_,ha,hd⟩ := rates hk hm hp

  have a := low_fees (div_nonneg (div_nonneg (nn 4) hs.le) pl.le)
    (div_nonneg (div_nonneg (nn 6) hs.le) pl.le) le hm (le_mul_of_one_le_right hm.le hl)
    (hk 10) ho ha hd (units L (coords z))
  rw [change_units hl,← scale_motion hs pp,adjust_flow hk hm hp,compose] at a
  have e := translate hk hm hp hx
  dsimp only at e
  unfold z at a
  rw [e] at a
  have id (w : ℝ) : m*L/2*(w/L)^2 = m/2/L*(w*w) := by field_simp
  have eqx (u w : ℝ) : cx (m*L) (k 10)*u*(k 10*w) = 24000*(m*L)*u*w := by
    have h := hk 10
    unfold cx
    field_simp
  simp [weighted,units,coords,Cube.adjust,id,eqx] at a
  unfold v z
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination a

#print axioms slow_row
end RatioCube
end
end GlobalEnvZ.Crossing.Net

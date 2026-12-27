import NetCoupledEndpoints
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Coupled

namespace Wide
open Profile

def coords (z : Species) : Vec := ![X z,Y z,U z,z 5,z 7,V z]

set_option maxHeartbeats 2000000 in
theorem translate (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) (hx : x ∈ pool E R) :
    let v := velocity k m E R x
    flow p (adp k m) m (k 10) (k 3) (k 6) (k 9) (x 4) (x 6) (coords (x-p)) =
      ![X v/(k 0+m),Y v,U v,v 5,v 7,V v] := by
  intro v
  let z := x-p
  have q : Chain k m 0 z v := by simpa using shift k m E R 1 0 x p hp
  have t := hp.2 2
  have c := hp.2 5
  have h := hp.2 7
  norm_num [envz_field] at t c h
  have p0 := hp.1 0
  have p1 := hp.1 1
  have p2 := hp.1 2
  have p3 := hp.1 3
  have p4 := hp.1 4
  have p5 := hp.1 5
  have p6 := hp.1 6
  obtain ⟨j,f,_,_⟩ := rates hk hm hp
  unfold delivery at j
  unfold Profile.supply at f
  field_simp at j f
  have ej : (k 10*p 7+m*(p 6+p 7))/p 5 = k 7 := by field_simp; linarith only [j]
  have ef : (k 10*p 7+m*(p 6+p 7+p 3+p 5))/p 2 = k 4 := by field_simp; linarith only [f]
  have et : (k 4+k 3+m)*(p 2/p 1) = k 2 := by field_simp; linarith only [t]
  have ec : (k 7+k 6+m)*p 5/(p 3*p 4) = k 5 := by field_simp; linarith only [c]
  have eh : (k 10+k 9+m)*p 7/(p 0*p 6) = k 8 := by field_simp; linarith only [h]
  change flow _ _ _ _ _ _ _ _ _ (coords z) = _
  unfold flow
  rw [ej,ef]
  dsimp only
  rw [et,ec,eh]
  ext i
  fin_cases i <;> simp [coords]
  · rw [q.first,adp_row hk hm hp]
  · rw [q.middle]; ring
  · rw [q.last]; ring
  · have tr := transfer_row hm hp hx
    change v 5 = k 5*x 4*(-U z-z 5)-k 5*p 3*(V z+z 5)-(k 6+k 7+m)*z 5 at tr
    rw [tr]; ring
  · simp [v,z,velocity,envz_field,X,V]
    linarith only [h]
  · unfold v
    rw [pooled]
    simp [net,V,z]
    field_simp at ej
    linarith only [ej]

#print axioms translate
end Wide
end Coupled
end
end GlobalEnvZ.Crossing.Net

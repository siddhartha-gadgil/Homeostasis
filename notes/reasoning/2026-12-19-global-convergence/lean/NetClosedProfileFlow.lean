import NetClosedProfileStrict
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace ClosedProfile
open Coupled Coupled.Wide Profile Cube Partition
theorem transfer_row (hp : Growth.PositiveSteady k m E R p)
    (ep : envzCons p = ![E,R]) (hx : x ∈ pool E R) :
    let z := x-p
    let v := velocity k m E R x
    v 5 = k 5*x 4*(-U z-z 5)-k 5*p 3*(V z+z 5)-(k 6+k 7+m)*z 5 := by
  intro z v
  have tx : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun hx.2 0
  have rx : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
  have tp : p 0+p 1+p 2+p 3+p 5+p 7 = E := congrFun ep 0
  have rp : p 4+p 5+p 6+p 7 = R := congrFun ep 1
  have pp : -U z-z 5 = x 3-p 3 := by simp [U,Y,X,z]; linarith
  have rr : -(V z+z 5) = x 4-p 4 := by simp [V,z]; linarith
  rw [pp,sub_eq_add_neg (_ * _ * _) (_ * _ * _),← mul_neg,rr]
  have q := hp.2 5
  change velocity k m E R p 5 = 0 at q
  simp [velocity,envz_field,v,z] at q ⊢
  linarith only [q]


theorem adp_row (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R p) (X Y H : ℝ) :
    (k 1*(Y-X)+k 0*(H-X)-m*X)/(k 0+m) =
      (p 0+(1-adp k m)*p 7)/p 1*(Y-X)+adp k m*H-X := by
  have a := hp.2 0
  have h := hp.2 7
  norm_num [envz_field] at a h
  have eq : k 1*p 1 = (k 0+m)*p 0 + m*p 7 := by linarith only [a,h]
  have w := add_pos_of_pos_of_nonneg (hk 0) hm
  have z := hp.1 1
  unfold adp
  field_simp
  linarith only [congrArg (fun v => v*(Y-X)) eq]


set_option maxHeartbeats 2000000 in
theorem translate (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R p) (ep : envzCons p = ![E,R]) (hx : x ∈ pool E R) :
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
  have j := (Dose.balances hp).output
  have f := (Dose.balances hp).input
  have ej : (k 10*p 7+m*(p 6+p 7))/p 5 = k 7 := by field_simp; linarith only [j]
  have ef : (k 10*p 7+m*(p 6+p 7+p 3+p 5))/p 2 = k 4 := by field_simp; linarith only [j,f]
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
  · have tr := transfer_row hp ep hx
    change v 5 = k 5*x 4*(-U z-z 5)-k 5*p 3*(V z+z 5)-(k 6+k 7+m)*z 5 at tr
    rw [tr]; ring
  · simp [v,z,velocity,envz_field,X,V]
    linarith only [h]
  · unfold v
    rw [pooled]
    simp [net,V,z]
    field_simp at ej
    linarith only [ej]


set_option maxHeartbeats 2500000 in
theorem adjust_flow (hk : ∀ j, 0 < k j) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R p) (r y : ℝ) (v : Vec) :
    Cube.motion p (adp k m) (atp k m) m (k 10) r y v =
    adjust (k 10) (atp k m) (slow k m) (off k m)
      (flow p (adp k m) m (k 10) (k 3) (k 6) (k 9) r y v) := by
  have p2 := hp.1 2
  have p5 := hp.1 5
  have j := (Dose.balances hp).output
  have f := (Dose.balances hp).input
  have ej : (k 10*p 7+m*(p 6+p 7))/p 5 = k 7 := by field_simp; linarith only [j]
  have ef : (k 10*p 7+m*(p 6+p 7+p 3+p 5))/p 2 = k 4 := by field_simp; linarith only [j,f]
  have h0 := hp.1 0
  have h1 := hp.1 1
  have h3 := hp.1 3
  have h4 := hp.1 4
  have h6 := hp.1 6
  have hd := add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) hm
  have hi := add_pos_of_pos_of_nonneg (add_pos (hk 7) (hk 6)) hm
  have hn := add_pos_of_pos_of_nonneg (add_pos (hk 10) (hk 9)) hm
  unfold Cube.motion flow
  rw [ej,ef]
  ext j
  fin_cases j <;> simp [Cube.adjust,atp,slow,off] <;> field_simp <;> ring



#print axioms translate
#print axioms adjust_flow
end ClosedProfile
end
end GlobalEnvZ.Crossing.Net

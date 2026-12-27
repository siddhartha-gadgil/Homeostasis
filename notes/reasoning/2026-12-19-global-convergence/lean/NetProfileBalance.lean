import NetProfileChemical
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile

def binding (p : Species) (e j r y X U C H : ℝ) :=
    j*(1+p 4/p 5)*C^2+(e*(1+p 6/p 7)-e^2/2)*H^2
    - j/p 3*(r*C*(-U-C)) - e/p 0*(y*H*(X-H))

set_option maxHeartbeats 550000 in
theorem balance (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) {e : ℝ} (cap : k 10/m ≤ 2*e) (hx : x ∈ pool E R) :
    let z := x-p
    let v := velocity k m E R x
    V z*V v+chargeC k p*(z 5*v 5)+chargeH k p m e*(z 7*v 7)+(m/2)*(V z*V z)+
      m*binding p e (k 7/m) (x 4) (x 6) (X z) (U z) (z 5) (z 7) ≤ 0 := by
  intro z v
  have eq : velocity k m E R p = 0 := funext hp.2
  have ee : V (velocity k m E R p) = 0 := by rw [eq]; simp [V]
  have vp : V v = k 7*z 5-k 10*z 7-m*V z := by
    rw [pooled] at ee
    unfold v
    rw [pooled]
    simp [V,net,z] at ee ⊢
    linarith only [ee]
  have vc : v 5 = k 5*x 4*(-U z-z 5)-k 5*p 3*(V z+z 5)-(k 6+k 7+m)*z 5 :=
    transfer_row hm hp hx
  have vh : v 7 = k 8*x 6*(X z-z 7)+k 8*p 0*(V z-z 7)-(k 9+k 10+m)*z 7 := by
    have q := congrFun eq 7
    simp [velocity,envz_field,v,z,X,V] at q ⊢
    linarith only [q]
  obtain ⟨a,b,c,d⟩ := charges hk hp e
  have ac : chargeC k p*k 5*p 3 = k 7 := by rw [a,div_mul_cancel₀ _ (hp.1 3).ne']
  have ch : chargeH k p m e*k 8*p 0 = m*e := by rw [c,div_mul_cancel₀ _ (hp.1 0).ne']
  rw [mul_div_assoc m e] at c
  rw [vp,vc,vh]
  unfold binding
  rw [show k 7/m/p 3 = (k 7/p 3)/m by ring]
  generalize X z = X₀
  generalize U z = U₀
  have h := mismatch hm (hk 10) cap (z 7) (V z)
  linarith only [h,congrArg (fun v => v*(z 5)*(V z+z 5)) ac,congrArg (fun v => v*z 7*(V z-z 7)) ch,
    congrArg (fun v => v*(z 5)^2) b,congrArg (fun v => v*(z 7)^2) d,
    congrArg (fun v => v*x 4*z 5*(-U₀-z 5)) a,congrArg (fun v => v*x 6*z 7*(X₀-z 7)) c,
    congrArg (fun v => v*(1+p 4/p 5)*(z 5)^2) (mul_div_cancel₀ (k 7) hm.ne'),
    congrArg (fun v => v*x 4*z 5*(-U₀-z 5)) (mul_div_cancel₀ (k 7/p 3) hm.ne')]

#print axioms balance
end Profile
end
end GlobalEnvZ.Crossing.Net

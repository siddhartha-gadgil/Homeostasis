import NetProfileBalance
import NetProfileBox
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile

def priceX (b : Weights) (k : Nine.Rates) (m : ℝ) := b.x*m/(k 0+m)
def priceY (b : Weights) (k : Nine.Rates) (m : ℝ) := b.y*((k 4+m)/(k 3+k 4+m))

set_option maxHeartbeats 650000 in
theorem row (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) {e : ℝ} (cap : k 10/m ≤ 2*e)
    {b : Weights} (h : test p R e b) (hx : x ∈ pool E R) :
    let z := x-p
    let v := velocity k m E R x
    V z*V v+chargeC k p*(z 5*v 5)+chargeH k p m e*(z 7*v 7)+(m/2)*(V z*V z)+
      priceX b k m*(X z*X v)+priceY b k m*(Y z*Y v)+b.u*(U z*U v) ≤ 0 := by
  intro z v
  have q : Chain k m 0 z v := by simpa using shift k m E R 1 0 x p hp
  have nn : ∀ i, 0 ≤ x i := hx.1
  have rx : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
  obtain ⟨j,f,l,d⟩ := rates hk hm hp
  have w := interpolate hr (nn 4) (nn 6) (by linarith only [rx,nn 5,nn 7]) h
    (div_pos (hk 10) hm) cap l d (X z) (Y z) (U z) (z 5) (z 7)
  rw [j,f] at w
  have a := balance hk hm hp cap hx
  dsimp only at a
  rw [q.first,q.middle,q.last]
  have xrow := adp_row hk hm hp (X z) (Y z) (z 7)
  have yrow := atp_row hk hm hp (X z) (Y z) (U z) (z 5)
  unfold form at w
  rw [← xrow] at w
  unfold binding at a
  unfold priceX priceY
  rw [div_eq_mul_inv _ (k 0+m)] at w ⊢
  linarith only [a,mul_nonneg hm.le w,congrArg (fun u => b.y*Y z*u) yrow,
    congrArg (fun u => b.u*U z*u*(Y z-U z)) (mul_div_cancel₀ (k 4) hm.ne'),
    congrArg (fun u => b.u*U z*u*z 5) (mul_div_cancel₀ (k 7) hm.ne')]

#print axioms row
end Profile
end
end GlobalEnvZ.Crossing.Net

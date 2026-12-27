import NetCoupledFlow
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Coupled

namespace Wide
open Profile

set_option maxHeartbeats 2000000 in
theorem scale (hs : 0 < s) (hp : ∀ i, 0 < p i) (l m o D I N r y : ℝ) (v : Vec) :
    flow (s • p) l m o D I N r y v = flow p l m o D I N (r/s) (y/s) v := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  have h6 := hp 6
  ext i
  fin_cases i <;> simp [flow] <;> field_simp <;> ring_nf <;> simp

theorem row (hk : ∀ i, 0 < k i) (hm : 0 < m) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • p)) (h : bundle p)
    (ho : 80*m ≤ k 10) (budget : k 3+k 6+k 9 ≤ 12*m) (hx : x ∈ pool E R) :
    let z := x-s • p
    let v := velocity k m E R x
    k 10/(k 0+m)*(X z*X v) + work (tune p (adp k m)) (Y z) (U z) (z 5) (z 7)
      (V z) (Y v) (U v) (v 5) (v 7) (V v) + m/100000*(V z*V z) ≤ 0 := by
  intro z v
  have pp : ∀ i, 0 < p i := by
    intro i
    exact pos_of_mul_pos_right (show 0 < s*p i from hp.1 i) hs.le
  have pr : 0 < amount p := by
    unfold amount
    exact add_pos (add_pos (add_pos (pp 4) (pp 5)) (pp 6)) (pp 7)
  have rx : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
  have rp : amount (s • p) = R := congrFun (Critical.equilibrium_totals hm _ hp.2) 1
  have eq : amount p*s = R := by rw [← rp]; simp [amount]; ring
  have nn : ∀ i, 0 ≤ x i := hx.1
  have le : x 4/s+x 6/s ≤ amount p := by
    rw [← add_div,div_le_iff₀ hs,eq]
    linarith only [rx,nn 5,nn 7]
  have a := all_corners pr h (div_nonneg (nn 4) hs.le) (div_nonneg (nn 6) hs.le) le
    ho (hk 3) (hk 6) (hk 9) budget (rates hk hm hp).2.2.1 (coords z)
  unfold cost at a
  rw [← scale hs pp] at a
  have e := translate hk hm hp hx
  dsimp only at e
  unfold z at a
  rw [e] at a
  simp [bill,coords] at a
  unfold v z
  linear_combination a

#print axioms row
end Wide
end Coupled
end
end GlobalEnvZ.Crossing.Net

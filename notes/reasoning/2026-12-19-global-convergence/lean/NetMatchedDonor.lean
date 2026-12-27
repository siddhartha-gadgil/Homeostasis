import NetMatchedGlobal
import NetBindingExample
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

def tuneRemoval (k : Nine.Rates) (m n : ℝ) :=
  matched k 1 ((n+k 10+m)/(k 9+k 10+m)) (k 6) n

theorem removal_vertex {a : Prices k p} {b : Weights} {r y v n : ℝ}
    (hv : 0 < v) (h : n+k 10+m = v*(k 9+k 10+m))
    (q : DonorVertex a m b r y) :
    DonorVertex (matchedPrices a (k 6) n zero_lt_one hv) m b r y := by
  intro X Y U D H
  apply (q X Y U D H).trans
  apply le_of_eq
  simp [donorLoss,Prices.last,matchedPrices,matched,h]
  field_simp

theorem removal_donor (hk : ∀ j, 0 < k j) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (a : Prices k p) (b : Weights)
    {B : ℝ} (pb : 0 < B) (cap : (1+m*boundCost k m R)*E ≤ m*deliveryTime k R*B)
    (low : DonorVertex a m b (R-B) 0) (high : DonorVertex a m b (R-B) B)
    {n : ℝ} (hn : 0 < n) :
    Growth.PositiveSteady (tuneRemoval k m n) m E R p ∧
      Robust.good (tuneRemoval k m n,m,E,R) := by
  have ph := add_pos (add_pos (hk 9) (hk 10)) hm
  have hv := div_pos (add_pos (add_pos hn (hk 10)) hm) ph
  have h := (div_mul_cancel₀ (n+k 10+m) ph.ne').symm
  obtain ⟨pos,steady⟩ := matched_steady hk hp zero_lt_one hv (hk 6) hn
    (one_mul _).symm h
  refine ⟨steady,binding_donor pos hm he hr steady _ b pb ?_
    (removal_vertex hv h low) (removal_vertex hv h high)⟩
  simpa [boundCost,deliveryTime,retryTime,waitingTime,tuneRemoval,matched] using cap

#print axioms removal_vertex
#print axioms removal_donor
end
end GlobalEnvZ.Crossing.Net

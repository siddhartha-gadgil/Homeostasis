import NetBarrier
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
local notation "Obs" => C(pool E R,ℝ)

def inventory (s a b : ℝ) : Lin :=
  s • phos + a • (pick 3+pick 5) + b • pick 2

theorem inventory_row {a b : ℝ} (ht : (s-a)*k 7 = 1)
    (hf : (a-b)*k 4-b*k 3 = 1) (hb : b*k 2 = 1) (hx : x ∈ pool E R) :
    inventory s a b (velocity k m E R x) =
    E-X x-x 3-s*k 10*x 7-m*inventory s a b x := by
  have tx : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun hx.2 0
  let v := velocity k m E R x
  change s*V v+a*(v 3+v 5)+b*v 2 =
    E-X x-x 3-s*k 10*x 7-m*(s*V x+a*(x 3+x 5)+b*x 2)
  rw [show V v = net k x-m*V x from pooled k m E R x,← tx]
  simp [v,velocity,envz_field,X,net]
  linear_combination x 5*ht + x 2*hf + x 1*hb

theorem capacity (st : Stationary k m μ) (hk : ∀ i, 0 < k i) (hm : 0 < m)
    {x : pool E R} (hx : x ∈ μ.support) :
    let a := (k 3+k 4)/(k 2*k 4)+1/k 4
    let s := a+1/k 7
    m*(s*V x.val+a*(x.val 3+x.val 5)+(1/k 2)*x.val 2) ≤ E := by
  intro a s
  have p2 := hk 2
  have p4 := hk 4
  have p7 := hk 7
  have ht : (s-a)*k 7 = 1 := by unfold s; field_simp; ring
  have hf : (a-1/k 2)*k 4-1/k 2*k 3 = 1 := by unfold a; field_simp; ring
  have hb : 1/k 2*k 2 = 1 := by field_simp
  have ps : 0 < s := by unfold s a; have := hk 3; positivity
  have h := barrier st (inventory s a (1/k 2)) (E/m) (by
    intro y hy l
    rw [inventory_row ht hf hb hy]
    have n : ∀ i, 0 ≤ y i := hy.1
    unfold X
    linarith only [(div_lt_iff₀ hm).mp l,n 0,n 7,n 3,
      mul_nonneg (mul_pos ps (hk 10)).le (n 7)]) hx
  rw [mul_comm]
  exact (le_div_iff₀ hm).mp h

#print axioms capacity
end
end GlobalEnvZ.Crossing.Net

import NetDonorGlobal
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

def loadTime (s a b d : ℝ) : Lin := inventory s a b + d • pick 5

theorem load_row {a b d : ℝ} (ht : (s-a-d)*k 7 = 1+d*k 6)
    (hf : (a-b)*k 4-b*k 3 = 1) (hb : b*k 2 = 1) (hx : x ∈ pool E R) :
    loadTime s a b d (velocity k m E R x) =
    E-X x-(1-d*k 5*x 4)*x 3-s*k 10*x 7-m*loadTime s a b d x := by
  have tx : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun hx.2 0
  let v := velocity k m E R x
  change s*V v+a*(v 3+v 5)+b*v 2+d*v 5 =
    E-X x-(1-d*k 5*x 4)*x 3-s*k 10*x 7-m*(s*V x+a*(x 3+x 5)+b*x 2+d*x 5)
  rw [show V v = net k x-m*V x from pooled k m E R x,← tx]
  simp [v,velocity,envz_field,X,net]
  linear_combination x 5*ht + x 2*hf + x 1*hb

def waitingTime (k : Nine.Rates) (R : ℝ) := 1/(k 5*R)

def retryTime (k : Nine.Rates) (R : ℝ) := (1+waitingTime k R*k 6)/k 7

def deliveryTime (k : Nine.Rates) (R : ℝ) :=
  (k 3+k 4)/(k 2*k 4)+1/k 4+waitingTime k R+retryTime k R

theorem binding_time (st : Stationary k m μ) (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hr : 0 < R) {x : pool E R} (hx : x ∈ μ.support) :
    let a := (k 3+k 4)/(k 2*k 4)+1/k 4
    m*(deliveryTime k R*V x.val+a*(x.val 3+x.val 5)+(1/k 2)*x.val 2+
      waitingTime k R*x.val 5) ≤ E := by
  intro a
  let s := deliveryTime k R
  let d := waitingTime k R
  have p2 := hk 2
  have p3 := hk 3
  have p4 := hk 4
  have p5 := hk 5
  have p6 := hk 6
  have p7 := hk 7
  have pd : 0 < d := by unfold d waitingTime; positivity
  have ps : 0 < s := by unfold s deliveryTime retryTime waitingTime; positivity
  have ht : (s-a-d)*k 7 = 1+d*k 6 := by
    change (a+d+(1+d*k 6)/k 7-a-d)*k 7 = _
    field_simp; ring
  have hf : (a-1/k 2)*k 4-1/k 2*k 3 = 1 := by unfold a; field_simp; ring
  have hb : 1/k 2*k 2 = 1 := by field_simp
  have h := barrier st (loadTime s a (1/k 2) d) (E/m) (by
    intro y hy l
    rw [load_row ht hf hb hy]
    have n : ∀ i, 0 ≤ y i := hy.1
    have ty : y 4+y 5+y 6+y 7 = R := congrFun hy.2 1
    have cap : d*k 5*y 4 ≤ 1 := by
      unfold d waitingTime
      field_simp
      linarith only [ty,n 5,n 6,n 7]
    unfold X
    linarith only [(div_lt_iff₀ hm).mp l,n 0,n 7,
      mul_nonneg (sub_nonneg.mpr cap) (n 3),mul_nonneg (mul_pos ps (hk 10)).le (n 7)]) hx
  rw [mul_comm]
  exact (le_div_iff₀ hm).mp h

#print axioms load_row
#print axioms binding_time
end
end GlobalEnvZ.Crossing.Net

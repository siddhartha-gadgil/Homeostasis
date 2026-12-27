import NetReserve
import NetPivots
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}

structure Band (k : Nine.Rates) (n : ℝ) : Prop where
  pos : ∀ i, 0 < k i
  big : 30 ≤ n
  a : k 0 ≤ 1/10
  b : k 1 ≤ 21/100
  cl : n ≤ k 2
  cu : k 2 ≤ n+3
  d : k 3 ≤ 1
  fl : n ≤ k 4
  fu : k 4 ≤ n+1
  i : k 6 ≤ 1
  j : k 7 = n
  rev : k 9+k 10 ≤ 11
  floor : 8 ≤ k 10
  cat : k 10 ≤ 10

variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

theorem regime (band : Band k n) (he : 0 < E) (ab : n*E ≤ R)
    (st : Stationary k 1 μ) {x : pool E R} (hx : x ∈ Measure.support μ) :
    5/8*R ≤ x.val 4 := by
  have h := reserve st band.pos one_pos hx
  rw [cycle,band.j] at h
  have pn : 0 < n := by linarith [band.big]
  have pc := band.pos 2
  have pf := band.pos 4
  have l : 9/10 ≤ n*((k 3+k 4)/(k 2*k 4)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [pf,mul_pos pn (band.pos 3),
      mul_le_mul_of_nonneg_right band.cu pf.le,mul_le_mul_of_nonneg_right band.big pf.le]
  have t : 9/10 ≤ n*(1/k 4) := by
    rw [← mul_div_assoc,le_div_iff₀ pf]; linarith [band.fu,band.big]
  have u : n*(1/n) = 1 := by field_simp
  have rx : x.val 4+x.val 5+x.val 6+x.val 7 = R := congrFun x.property.2 1
  have nn : ∀ i, 0 ≤ x.val i := x.property.1
  have w : 0 ≤ R-x.val 4 := by linarith only [rx,nn 5,nn 6,nn 7]
  have j : 28/10 ≤ n*((k 3+k 4)/(k 2*k 4)+1/k 4+1/n) := by linarith only [l,t,u]
  linarith only [mul_le_mul_of_nonneg_left h pn.le,mul_le_mul_of_nonneg_right j w,
    mul_le_mul_of_nonneg_right band.big he.le,ab,congrArg (fun a => a*E) u,he]

end Wide
#print axioms Wide.regime
end
end GlobalEnvZ.Crossing.Net

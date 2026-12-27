import NetReserve
import NetPivots
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}

structure Region (k : Nine.Rates) (n : ℝ) : Prop where
  pos : ∀ i, 0 < k i
  big : 30 ≤ n
  a : k 0 ≤ 1/10
  b : k 1 ≤ 21/100
  effective : n*(k 3+k 4) ≤ 7/6*(k 2*k 4)
  speed : n ≤ 5/2*k 4
  j : k 7 = n
  rev : k 9+k 10 ≤ 11
  floor : 8 ≤ k 10
  cat : k 10 ≤ 10

structure Band (k : Nine.Rates) (n : ℝ) : Prop extends Region k n where
  fl : n ≤ k 4
  cl : n ≤ k 2
  cu : k 2 ≤ n+3
  d : k 3 ≤ 1
  fu : k 4 ≤ n+1
  i : k 6 ≤ 1

theorem effective_of_separate (hn : 0 < n) (hc : n ≤ k 2) (hf : n ≤ k 4)
    (hd : 6*k 3 ≤ k 2) : n*(k 3+k 4) ≤ 7/6*(k 2*k 4) := by
  linarith only [mul_le_mul_of_nonneg_left hd hn.le,
    mul_le_mul_of_nonneg_right hc (hn.le.trans hf),
    mul_le_mul_of_nonneg_left hf (hn.le.trans hc)]

def Supply (k : Nine.Rates) (n E R : ℝ) := (1+1/n)*E ≤ 3/8*cycle k*R

theorem time_pos (band : Region k n) : 0 < cycle k := by
  have := band.pos 2
  have := band.pos 3
  have := band.pos 4
  have := band.pos 7
  unfold cycle
  positivity

theorem supply_of_band (band : Band k n) (he : 0 < E) (ab : n*E ≤ R) : Supply k n E R := by
  unfold Supply
  have pn : 0 < n := by linarith [band.big]
  have pc := band.pos 2
  have pf := band.pos 4
  have l : 9/10 ≤ n*((k 3+k 4)/(k 2*k 4)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [pf,mul_pos pn (band.pos 3),
      mul_le_mul_of_nonneg_right band.cu pf.le,mul_le_mul_of_nonneg_right band.big pf.le]
  have t : 9/10 ≤ n*(1/k 4) := by
    rw [← mul_div_assoc,le_div_iff₀ pf]; linarith [band.fu,band.big]
  have j : 28/10 ≤ n*cycle k := by
    rw [cycle,band.j]
    linarith only [l,t,one_div_mul_cancel pn.ne']
  linarith only [mul_le_mul_of_nonneg_left ab (time_pos band.toRegion).le,
    mul_le_mul_of_nonneg_right j he.le,
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) band.big) he.le,he]

theorem regime {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
    (band : Region k n) (ab : Supply k n E R) (st : Stationary k 1 μ)
    {x : pool E R} (hx : x ∈ μ.support) : 5/8*R ≤ x.val 4 := by
  have h := reserve st band.pos one_pos hx
  have q : 1/k 7 = 1/n := by rw [band.j]
  rw [q] at h
  apply le_of_mul_le_mul_left _ (time_pos band)
  unfold Supply at ab
  linarith only [h,ab]

end Wide
#print axioms Wide.effective_of_separate
#print axioms Wide.regime
#print axioms Wide.supply_of_band
end
end GlobalEnvZ.Crossing.Net
